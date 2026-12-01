import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124105__k11

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents
open PEqualNP.ReadOnceFormula

private def tbl (i j : Fin 6) : Bool := Nat.testBit 870284744 (6 * i.val + j.val)

private def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [10, 11]⟩,
     ⟨.or, [14, 15]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [13, 17]⟩,
     ⟨.and, [4, 16]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

private theorem circuitMono : Monotone2 circuit := by
  intro g hg
  simp [circuit] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem circuitEarlier : ReadsBack 12 circuit := by
  change ∀ j < circuit.gates.length, ∀ i ∈ (gateAt circuit j).inputs, i < 12 + j
  decide

private theorem circuitCorrect : Represents tbl circuit := by decide

private def wires (gs : List Gate) (x : List Bool) : List Bool :=
  (⟨gs, 0⟩ : Circuit).wires x

private theorem wiresLength (gs : List Gate) (x : List Bool) :
    (wires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wires, Circuit.wires]
  | cons g gs ih =>
    simp only [wires, Circuit.wires, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih]
    simp
    omega

private theorem wiresSnoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wires (gs ++ [g]) x = wires gs x ++
      [g.op.eval (g.inputs.map fun i => (wires gs x).getD i false)] := by
  simp [wires, Circuit.wires, List.foldl_append]

private theorem readSnoc (V : List Bool) (e : Bool) (i : Nat) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst i
    simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem opMono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : Nat → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

private theorem wiresMono (gs : List Gate)
    (hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hlen : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wires gs x).getD i false = true → (wires gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have hp := ih (fun g' h' => hop g' (List.mem_append_left _ h'))
    intro i
    rw [wiresSnoc, wiresSnoc, readSnoc, readSnoc, wiresLength, wiresLength, hlen]
    split_ifs
    · exact opMono g (hop g (by simp)) _ _ hp
    · exact hp i

private def bits (x : Fin 12 → Bool) : List Bool := List.ofFn x

private def startBits (P : Finset Nat) : Fin 12 → Bool := fun i => decide (i.val ∈ P)

private theorem bitsGet (x : Fin 12 → Bool) (i : Nat) :
    (bits x).getD i false = if h : i < 12 then x ⟨i, h⟩ else false := by
  by_cases hi : i < 12
  · rw [dite_eq_left hi, List.getD_eq_getElem _ _ (by simpa only [bits, List.length_ofFn] using hi)]
    exact List.getElem_ofFn _
  · rw [dite_eq_right hi, List.getD_eq_default _ _ (by simpa only [bits, List.length_ofFn] using Nat.le_of_not_gt hi)]

private theorem bitsGetSet (P : Finset Nat) (i : Nat) :
    (bits (startBits P)).getD i false = decide (i < 12 ∧ i ∈ P) := by
  rw [bitsGet]
  split_ifs with hi <;> simp [startBits, hi]

private theorem inputPair (u v : Fin 6) :
    oneEach u v = bits (startBits {u.val, 6 + v.val}) := by
  have hu := u.isLt
  have hv := v.isLt
  apply List.ext_getElem
  · simp [oneEach, bits]
  · intro i h1 h2
    simp only [oneEach, bits, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < 6
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, startBits, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, startBits, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

private def Earlier (gs : List Gate) : Prop := ReadsBack 12 ⟨gs, 0⟩

private theorem earlierSnoc {gs : List Gate} {g : Gate} (h : Earlier (gs ++ [g])) :
    Earlier gs ∧ ∀ i ∈ g.inputs, i < 12 + gs.length := by
  constructor
  · intro j hj i hi
    have hj' : j < gs.length := hj
    have same : gateAt (⟨gs ++ [g], 0⟩ : Circuit) j = gateAt (⟨gs, 0⟩ : Circuit) j :=
      List.getD_append _ _ _ _ hj'
    exact h j (by simp; omega) i (same.symm ▸ hi)
  · intro i hi
    have same : gateAt (⟨gs ++ [g], 0⟩ : Circuit) gs.length = g := by
      simp [gateAt]
    exact h gs.length (by simp) i (same.symm ▸ hi)

private def On (φ : Formula 12) (P : Finset Nat) : Bool := φ.eval (startBits P)

private theorem formulaZero (φ : Formula 12) : On φ ∅ = false := by
  induction φ with
  | leaf i => simp [On, Formula.eval, startBits]
  | node op l r il ir =>
    cases op
    · change (On l ∅ && On r ∅) = false
      rw [il, ir]
      rfl
    · change (On l ∅ || On r ∅) = false
      rw [il, ir]
      rfl

private theorem formulaAgrees (φ : Formula 12) (x y : Fin 12 → Bool)
    (h : ∀ i ∈ φ.leaves, x i = y i) : φ.eval x = φ.eval y := by
  induction φ with
  | leaf i => exact h i (by simp [Formula.leaves])
  | node op l r il ir =>
    have hl := il (fun i hi => h i (by simp [Formula.leaves, hi]))
    have hr := ir (fun i hi => h i (by simp [Formula.leaves, hi]))
    cases op <;> simp [Formula.eval, hl, hr]

private theorem pairRemove (φ : Formula 12) (p q : Fin 12) (hq : q ∉ φ.leaves) :
    On φ {p.val, q.val} = On φ {p.val} := by
  apply formulaAgrees
  intro i hi
  have ne : i.val ≠ q.val := fun e => hq (Fin.ext e ▸ hi)
  simp [startBits, ne]

private theorem pairHasLeaf (φ : Formula 12) (p q : Fin 12)
    (yes : On φ {p.val, q.val} = true) : p ∈ φ.leaves ∨ q ∈ φ.leaves := by
  by_contra! h
  have eq := pairRemove φ p q h.2
  have one : On φ {p.val} = On φ ∅ := by
    apply formulaAgrees
    intro i hi
    have ne : i.val ≠ p.val := fun e => h.1 (Fin.ext e ▸ hi)
    simp [startBits, ne]
  rw [eq, one, formulaZero] at yes
  cases yes

private theorem pairHasBoth (φ : Formula 12) (p q : Fin 12)
    (singleP : On φ {p.val} = false) (singleQ : On φ {q.val} = false)
    (yes : On φ {p.val, q.val} = true) : p ∈ φ.leaves ∧ q ∈ φ.leaves := by
  constructor
  · by_contra h
    have e := pairRemove φ q p h
    rw [Finset.pair_comm q.val p.val] at e
    rw [e, singleQ] at yes
    cases yes
  · by_contra h
    rw [pairRemove φ p q h, singleP] at yes
    cases yes

private theorem evalAnd (l r : Formula 12) (P : Finset Nat) :
    On (.node .and l r) P = (On l P && On r P) := rfl

private theorem evalOr (l r : Formula 12) (P : Finset Nat) :
    On (.node .or l r) P = (On l P || On r P) := rfl

private theorem andSplits (l r : Formula 12) (p q : Fin 12)
    (d : l.leaves.Disjoint r.leaves)
    (yes : On (.node .and l r) {p.val, q.val} = true) :
    (p ∈ l.leaves ∧ q ∈ r.leaves) ∨ (q ∈ l.leaves ∧ p ∈ r.leaves) := by
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp yes
  rcases pairHasLeaf l p q hl with hpl | hql <;> rcases pairHasLeaf r p q hr with hpr | hqr
  · exact False.elim (d hpl hpr)
  · exact Or.inl ⟨hpl, hqr⟩
  · exact Or.inr ⟨hql, hpr⟩
  · exact False.elim (d hql hqr)

private theorem fourCorners (φ : Formula 12) (nd : φ.leaves.Nodup) (a b c d : Fin 12)
    (s : ∀ i ∈ ({a,b,c,d} : Finset (Fin 12)), On φ {i.val} = false)
    (ac : On φ {a.val,c.val} = true) (ad : On φ {a.val,d.val} = true)
    (bc : On φ {b.val,c.val} = true) : On φ {b.val,d.val} = true := by
  induction φ with
  | leaf i =>
    rcases pairHasLeaf (.leaf i) a c ac with h | h
    · simp [Formula.leaves] at h
      subst i
      have hs := s a (by simp)
      simp [On, Formula.eval, startBits] at hs
    · simp [Formula.leaves] at h
      subst i
      have hs := s c (by simp)
      simp [On, Formula.eval, startBits] at hs
  | node op l r il ir =>
    obtain ⟨ln, rn, cross⟩ := List.nodup_append.mp nd
    have apart : l.leaves.Disjoint r.leaves := by
      intro i h₁ h₂
      exact cross i h₁ i h₂ rfl
    cases op
    · rcases andSplits l r a c apart ac with ⟨la, rc⟩ | ⟨lc, ra⟩
      · have rd : d ∈ r.leaves := by
          rcases andSplits l r a d apart ad with hd | hd
          · exact hd.2
          · exact False.elim (apart la hd.2)
        have lb : b ∈ l.leaves := by
          rcases andSplits l r b c apart bc with hb | hb
          · exact hb.1
          · exact False.elim (apart hb.1 rc)
        have bl : On l {b.val,c.val} = true := (Bool.and_eq_true_iff.mp bc).1
        have dr : On r {a.val,d.val} = true := (Bool.and_eq_true_iff.mp ad).2
        rw [pairRemove l b c (fun h => apart h rc)] at bl
        rw [Finset.pair_comm a.val d.val] at dr
        rw [pairRemove r d a (apart la)] at dr
        rw [evalAnd, pairRemove l b d (fun h => apart h rd),
          Finset.pair_comm b.val d.val,
          pairRemove r d b (apart lb), bl, dr]
        rfl
      · have ld : d ∈ l.leaves := by
          rcases andSplits l r a d apart ad with hd | hd
          · exact False.elim (apart hd.1 ra)
          · exact hd.1
        have rb : b ∈ r.leaves := by
          rcases andSplits l r b c apart bc with hb | hb
          · exact False.elim (apart lc hb.2)
          · exact hb.2
        have br : On r {b.val,c.val} = true := (Bool.and_eq_true_iff.mp bc).2
        have dl : On l {a.val,d.val} = true := (Bool.and_eq_true_iff.mp ad).1
        rw [pairRemove r b c (apart lc)] at br
        rw [Finset.pair_comm a.val d.val,
          pairRemove l d a (fun h => apart h ra)] at dl
        rw [evalAnd, pairRemove r b d (apart ld),
          Finset.pair_comm b.val d.val,
          pairRemove l d b (fun h => apart h rb), dl, br]
        rfl
    · have sl : ∀ i ∈ ({a,b,c,d} : Finset (Fin 12)), On l {i.val} = false := fun i hi =>
        (Bool.or_eq_false_iff.mp (s i hi)).1
      have sr : ∀ i ∈ ({a,b,c,d} : Finset (Fin 12)), On r {i.val} = false := fun i hi =>
        (Bool.or_eq_false_iff.mp (s i hi)).2
      rcases Bool.or_eq_true_iff.mp ac with h | h
      · have ⟨la, lc⟩ := pairHasBoth l a c (sl a (by simp)) (sl c (by simp)) h
        have had : On l {a.val,d.val} = true := by
          rcases Bool.or_eq_true_iff.mp ad with ok | no
          · exact ok
          · exact False.elim (apart la (pairHasBoth r a d (sr a (by simp)) (sr d (by simp)) no).1)
        have hbc : On l {b.val,c.val} = true := by
          rcases Bool.or_eq_true_iff.mp bc with ok | no
          · exact ok
          · exact False.elim (apart lc (pairHasBoth r b c (sr b (by simp)) (sr c (by simp)) no).2)
        exact Bool.or_eq_true_iff.mpr (Or.inl (il ln sl h had hbc))
      · have ⟨ra, rc⟩ := pairHasBoth r a c (sr a (by simp)) (sr c (by simp)) h
        have had : On r {a.val,d.val} = true := by
          rcases Bool.or_eq_true_iff.mp ad with no | ok
          · exact False.elim (apart (pairHasBoth l a d (sl a (by simp)) (sl d (by simp)) no).1 ra)
          · exact ok
        have hbc : On r {b.val,c.val} = true := by
          rcases Bool.or_eq_true_iff.mp bc with no | ok
          · exact False.elim (apart (pairHasBoth l b c (sl b (by simp)) (sl c (by simp)) no).2 rc)
          · exact ok
        exact Bool.or_eq_true_iff.mpr (Or.inr (ir rn sr h had hbc))

private def Forest (gs : List Gate) (N : Finset Nat) : Prop :=
  ∃ F : Nat → Formula 12,
    (∀ i ∈ N, ∀ x : Fin 12 → Bool, (F i).eval x = (wires gs (bits x)).getD i false) ∧
    (∀ i ∈ N, (F i).leaves.Nodup) ∧
    ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (F i).leaves.Disjoint (F j).leaves

private theorem frontier (gs : List Gate) (hm : Monotone2 ⟨gs, 0⟩) (he : Earlier gs) :
    ∀ N : Finset Nat, (∀ i ∈ N, i < 12 + gs.length) →
      ∃ S : Finset Nat, S.card ≤ N.card + gs.length ∧
        (∀ x y : Fin 12 → Bool, (∀ i ∈ S, (bits x).getD i false = (bits y).getD i false) →
          ∀ i ∈ N, (wires gs (bits x)).getD i false = (wires gs (bits y)).getD i false) ∧
        (S.card = N.card + gs.length → Forest gs N) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro N hN
    refine ⟨N, by simp, fun x y h i hi => h i hi, fun _ => ?_⟩
    let F (i : Nat) : Formula 12 := if h : i < 12 then .leaf ⟨i, h⟩ else .leaf 0
    have bound (i : Nat) (hi : i ∈ N) : i < 12 := by simpa using hN i hi
    refine ⟨F, ?_, ?_, ?_⟩
    · intro i hi x
      simp only [F, dite_eq_left (bound i hi), Formula.eval, wires, Circuit.wires, List.foldl_nil]
      rw [bitsGet, dite_eq_left (bound i hi)]
    · intro i hi
      simp [F, bound i hi, Formula.leaves]
    · intro i hi j hj ne
      simp only [F, dite_eq_left (bound i hi), dite_eq_left (bound j hj), Formula.leaves]
      intro v hv hw
      simp only [List.mem_singleton] at hv hw
      exact ne (congrArg Fin.val (hv.symm.trans hw))
  | append_singleton gs g ih =>
    intro N range
    let k := 12 + gs.length
    have ops : Monotone2 ⟨gs, 0⟩ := fun a ha => hm a (List.mem_append_left _ ha)
    have early := earlierSnoc he
    have legal := hm g (by simp)
    have step (x : Fin 12 → Bool) (i : Nat) :
        (wires (gs ++ [g]) (bits x)).getD i false =
          if i = k then g.op.eval (g.inputs.map fun j => (wires gs (bits x)).getD j false)
          else (wires gs (bits x)).getD i false := by
      rw [wiresSnoc, readSnoc, wiresLength]
      simp only [bits, List.length_ofFn, k]
    have below (i : Nat) (hi : i ∈ N) (ne : i ≠ k) : i < k := by
      have := range i hi
      simp only [List.length_append, List.length_singleton] at this
      omega
    by_cases inN : k ∈ N
    · let B := N.erase k
      let I := g.inputs.toFinset
      let M := B ∪ I
      have rangeM : ∀ i ∈ M, i < 12 + gs.length := by
        intro i hi
        rcases Finset.mem_union.1 hi with h | h
        · exact below i (Finset.mem_erase.1 h).2 (Finset.mem_erase.1 h).1
        · exact early.2 i (List.mem_toFinset.1 h)
      obtain ⟨S, size, observes, tight⟩ := ih ops early.1 M rangeM
      have bCard : B.card + 1 = N.card := by
        rw [show B = N.erase k from rfl, Finset.card_erase_of_mem inN]
        have := Finset.card_pos.2 ⟨k, inN⟩
        omega
      have iCard : I.card ≤ g.inputs.length := List.toFinset_card_le g.inputs
      have lr : g.inputs.length ≤ 2 := legal.2
      have mBound : M.card ≤ B.card + I.card := Finset.card_union_le _ _
      refine ⟨S, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · intro x y eq i hi
        rw [step, step]
        split_ifs with same
        · congr 1
          apply List.map_congr_left
          intro j hj
          exact observes x y eq j (Finset.mem_union_right _ (List.mem_toFinset.2 hj))
        · exact observes x y eq i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨same, hi⟩))
      · intro eq
        simp only [List.length_append, List.length_singleton] at eq
        have mExact : M.card = N.card + 1 := by omega
        have iExact : I.card = 2 := by omega
        have len : g.inputs.length = 2 := by omega
        obtain ⟨a, b, inputs⟩ := List.length_eq_two.mp len
        have ab : a ≠ b := by
          intro e
          have one : I.card = 1 := by simp [I, inputs, e]
          omega
        have dis : Disjoint B I := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
          have h := Finset.card_union_add_card_inter B I
          change M.card + (B ∩ I).card = B.card + I.card at h
          omega
        have ai : a ∈ I := by simp [I, inputs]
        have bi : b ∈ I := by simp [I, inputs]
        have am : a ∈ M := Finset.mem_union_right _ ai
        have bm : b ∈ M := Finset.mem_union_right _ bi
        obtain ⟨F, eval, nodup, apart⟩ := tight (by omega)
        have op : g.op = GateOp.and ∨ g.op = GateOp.or := by
          simpa using legal.1
        let operation : Op := if g.op = GateOp.and then .and else .or
        let newF (i : Nat) : Formula 12 := if i = k then .node operation (F a) (F b) else F i
        have rest (i : Nat) (hi : i ∈ N) (ne : i ≠ k) : i ∈ M :=
          Finset.mem_union_left _ (Finset.mem_erase.2 ⟨ne, hi⟩)
        have nia (i : Nat) (hi : i ∈ N) (ne : i ≠ k) : i ≠ a := by
          intro e
          subst i
          exact (Finset.disjoint_left.mp dis) (Finset.mem_erase.2 ⟨ne, hi⟩) ai
        have nib (i : Nat) (hi : i ∈ N) (ne : i ≠ k) : i ≠ b := by
          intro e
          subst i
          exact (Finset.disjoint_left.mp dis) (Finset.mem_erase.2 ⟨ne, hi⟩) bi
        refine ⟨newF, ?_, ?_, ?_⟩
        · intro i hi x
          rw [step]
          by_cases ik : i = k
          · have ea := eval a am x
            have eb := eval b bm x
            rcases op with h | h <;>
              simp [newF, ik, operation, inputs, h, Formula.eval, GateOp.eval, ea, eb]
          · simpa only [newF, ite_eq_right ik] using eval i (rest i hi ik) x
        · intro i hi
          by_cases ik : i = k
          · simp only [newF, ite_eq_left ik, Formula.leaves]
            exact List.nodup_append.mpr ⟨nodup a am, nodup b bm, fun u hu v hv e =>
              (apart a am b bm ab) (e ▸ hu) hv⟩
          · simpa only [newF, ite_eq_right ik] using nodup i (rest i hi ik)
        · intro i hi j hj ij
          by_cases ik : i = k
          · have jk : j ≠ k := fun e => ij (ik.trans e.symm)
            simp only [newF, ite_eq_left ik, ite_eq_right jk, Formula.leaves]
            intro v vL vR
            rcases List.mem_append.1 vL with h | h
            · exact (apart a am j (rest j hj jk) (Ne.symm (nia j hj jk))) h vR
            · exact (apart b bm j (rest j hj jk) (Ne.symm (nib j hj jk))) h vR
          · by_cases jk : j = k
            · simp only [newF, ite_eq_left jk, ite_eq_right ik, Formula.leaves]
              intro v vL vR
              rcases List.mem_append.1 vR with h | h
              · exact (apart i (rest i hi ik) a am (nia i hi ik)) vL h
              · exact (apart i (rest i hi ik) b bm (nib i hi ik)) vL h
            · simpa only [newF, ite_eq_right ik, ite_eq_right jk] using
                apart i (rest i hi ik) j (rest j hj jk) ij
    · obtain ⟨S, size, observes, _⟩ := ih ops early.1 N (fun i hi => below i hi (fun e => inN (e ▸ hi)))
      refine ⟨S, by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
      · intro x y eq i hi
        have ne : i ≠ k := fun e => inN (e ▸ hi)
        simp only [step, ite_eq_right ne]
        exact observes x y eq i hi
      · intro eq
        simp only [List.length_append, List.length_singleton] at eq
        omega

private def required : Finset Nat := {0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11}

private theorem subsetMonotone (C : Circuit) (hm : Monotone2 C) (P Q : Finset Nat) (sub : P ⊆ Q)
    (on : C.eval (bits (startBits P)) = true) : C.eval (bits (startBits Q)) = true := by
  exact wiresMono C.gates (fun g hg => (hm g hg).1) _ _ (by simp [bits]) (fun i eq => by
    simp only [bitsGetSet, decide_eq_true_eq] at eq ⊢
    exact ⟨eq.1, sub eq.2⟩) C.output on

private theorem requiredWires (C : Circuit) (hm : Monotone2 C) (rep : Represents tbl C)
    (S : Finset Nat) (observes : ∀ x y : Fin 12 → Bool,
      (∀ i ∈ S, (bits x).getD i false = (bits y).getD i false) →
      C.eval (bits x) = C.eval (bits y)) : required ⊆ S := by
  have onPair (u v : Fin 6) : C.eval (bits (startBits {u.val, 6 + v.val})) = tbl u v := by
    rw [← inputPair]
    exact rep u v
  have eraseEq (P : Finset Nat) (i : Nat) (absent : i ∉ S) :
      C.eval (bits (startBits P)) = C.eval (bits (startBits (P.erase i))) := by
    apply observes
    intro j hj
    have ne : j ≠ i := fun e => absent (e ▸ hj)
    rw [bitsGetSet, bitsGetSet]
    simp [Finset.mem_erase, ne]
  intro i hi
  have i12 : i < 12 := by simp [required] at hi; omega
  have certificate : ∀ j : Fin 12, j.val ∈ required →
      (∃ u v u' : Fin 6, j.val = u.val ∧ tbl u v = true ∧ tbl u' v = false) ∨
        (∃ u v v' : Fin 6, j.val = 6 + v.val ∧ tbl u v = true ∧ tbl u v' = false) := by decide
  by_contra absent
  rcases certificate ⟨i, i12⟩ hi with ⟨u, v, u', rfl, yes, no⟩ | ⟨u, v, v', rfl, yes, no⟩
  · have eq := eraseEq {u.val, 6 + v.val} u.val absent
    rw [onPair, yes] at eq
    have absurd := subsetMonotone C hm _ {u'.val, 6 + v.val} (fun j hj => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      tauto) eq.symm
    rw [onPair, no] at absurd
    cases absurd
  · have eq := eraseEq {u.val, 6 + v.val} (6 + v.val) absent
    rw [onPair, yes] at eq
    have absurd := subsetMonotone C hm _ {u.val, 6 + v'.val} (fun j hj => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      tauto) eq.symm
    rw [onPair, no] at absurd
    cases absurd

private theorem lower (C : Circuit) (hm : Monotone2 C) (he : ReadsBack 12 C)
    (rep : Represents tbl C) : 11 ≤ C.size := by
  classical
  have out : C.output < 12 + C.gates.length := by
    by_contra! tooLarge
    have e := rep 0 3
    rw [inputPair] at e
    change (wires C.gates (bits (startBits {0, 6 + (3 : Fin 6).val}))).getD C.output false =
      tbl 0 3 at e
    rw [List.getD_eq_default _ _ (by simpa only [wiresLength, bits, List.length_ofFn] using tooLarge)] at e
    cases e
  obtain ⟨S, size, observes, tight⟩ := frontier C.gates hm he {C.output} (by simpa using out)
  have sub := requiredWires C hm rep S (fun x y eq => observes x y eq _ (by simp))
  have count : 11 ≤ S.card := by
    have h := Finset.card_le_card sub
    exact (by decide : required.card = 11) ▸ h
  by_contra! small
  have length : C.gates.length ≤ 10 := by simpa [Circuit.size] using Nat.le_of_lt_succ small
  have exactSpent : S.card = ({C.output} : Finset Nat).card + C.gates.length := by simp at size ⊢; omega
  obtain ⟨F, eval, noDuplicates, _⟩ := tight exactSpent
  let φ := F C.output
  have nodup : φ.leaves.Nodup := noDuplicates _ (by simp)
  have exactEval (S : Finset Nat) : On φ S = C.eval (bits (startBits S)) := eval _ (by simp) _
  have pair (u v : Fin 6) : On φ {u.val, 6 + v.val} = tbl u v := by
    rw [exactEval, ← inputPair]
    exact rep u v
  have single : ∀ i ∈ ({1, 4, 6, 8} : Finset (Fin 12)), On φ {i.val} = false := by
    intro i hi
    have witnesses : ∀ t ∈ ({1, 4, 6, 8} : Finset (Fin 12)),
        ∃ u v : Fin 6, (t.val = u.val ∨ t.val = 6 + v.val) ∧ tbl u v = false := by decide
    obtain ⟨u, v, p, q⟩ := witnesses i hi
    cases e : On φ {i.val}
    · rfl
    · rw [exactEval] at e
      have impossible := subsetMonotone C hm _ {u.val, 6 + v.val} (by simpa using p) e
      rw [← exactEval, pair, q] at impossible
      cases impossible
  have ac : On φ {(1 : Fin 12).val, (6 : Fin 12).val} = true := pair 1 0
  have ad : On φ {(1 : Fin 12).val, (8 : Fin 12).val} = true := pair 1 2
  have bc : On φ {(4 : Fin 12).val, (6 : Fin 12).val} = true := pair 4 0
  have bd : On φ {(4 : Fin 12).val, (8 : Fin 12).val} = false := pair 4 2
  exact Bool.noConfusion (bd.symm.trans (fourCorners φ nodup 1 4 6 8 single ac ad bc))

end PEqualNP.Outside.V_meta_124105__k11

open PEqualNP.Outside.V_meta_124105__k11 in
theorem PEqualNP.Outside.V_meta_124105__k11 :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 11 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C) ∧
    (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C →
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C →
      11 ≤ C.size) :=
  ⟨⟨circuit, circuitMono, circuitEarlier, by decide, circuitCorrect⟩, lower⟩
