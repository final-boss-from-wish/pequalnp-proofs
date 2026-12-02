import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

namespace PEqualNP.Outside.L_lib_6548

private def pnpBits (x : Fin 64) (i : Fin 6) : Bool := x.val.testBit i.val

private def pnpIndex (x : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

private def pnpTable (x : Nat) : Bool :=
  Nat.testBit ((4222188791 : Nat) + (106303408 : Nat) * 4294967296) x

private def pnpPacking : Finset (Fin 64) :=
  {1, 2, 7, 11, 13, 16, 19, 25, 30, 36, 40, 49, 54, 58}

set_option maxRecDepth 100000 in
private theorem pnpIndexBits : ∀ a : Fin 64, pnpIndex (pnpBits a) = a.val := by
  decide +kernel

private theorem pnpPackingSize : pnpPacking.card = 14 := by
  decide +kernel

private theorem pnpPackingTrue : ∀ a ∈ pnpPacking, pnpTable a.val = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pnpSeparated :
    ∀ a b : Fin 64, a ∈ pnpPacking → b ∈ pnpPacking → a ≠ b →
      ∃ c : Fin 64, pnpTable c.val = false ∧
        ∀ i : Fin 6, pnpBits c i = pnpBits a i ∨ pnpBits c i = pnpBits b i := by
  decide +kernel

end PEqualNP.Outside.L_lib_6548

theorem PEqualNP.Outside.L_lib_6548 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4222188791 : Nat) + (106303408 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  classical
  rintro ⟨cover, small, coverExact⟩
  change (∀ x : Fin 6 → Bool, PEqualNP.Outside.L_lib_6548.pnpTable (PEqualNP.Outside.L_lib_6548.pnpIndex x) = true ↔
    ∃ cube ∈ cover, ∀ i : Fin 6, cube i = 2 ∨ cube i = (if x i then 1 else 0)) at coverExact
  have hasCube (a : Fin 64) (ha : a ∈ PEqualNP.Outside.L_lib_6548.pnpPacking) :
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = 2 ∨ cube i = (if PEqualNP.Outside.L_lib_6548.pnpBits a i then 1 else 0) := by
    apply (coverExact (PEqualNP.Outside.L_lib_6548.pnpBits a)).mp
    rw [PEqualNP.Outside.L_lib_6548.pnpIndexBits]
    exact PEqualNP.Outside.L_lib_6548.pnpPackingTrue a ha
  let pick (a : Fin 64) : Fin 6 → Fin 3 :=
    if ha : a ∈ PEqualNP.Outside.L_lib_6548.pnpPacking then Classical.choose (hasCube a ha) else fun _ => 0
  have pickSpec (a : Fin 64) (ha : a ∈ PEqualNP.Outside.L_lib_6548.pnpPacking) :
      pick a ∈ cover ∧ ∀ i : Fin 6, pick a i = 2 ∨ pick a i = (if PEqualNP.Outside.L_lib_6548.pnpBits a i then 1 else 0) := by
    simpa only [pick, dif_pos ha] using Classical.choose_spec (hasCube a ha)
  have injective : Set.InjOn pick (↑PEqualNP.Outside.L_lib_6548.pnpPacking : Set (Fin 64)) := by
    intro a ha b hb eq
    by_contra different
    obtain ⟨c, rejected, onHull⟩ := PEqualNP.Outside.L_lib_6548.pnpSeparated a b ha hb different
    have includes (i : Fin 6) : pick a i = 2 ∨ pick a i = (if PEqualNP.Outside.L_lib_6548.pnpBits c i then 1 else 0) := by
      rcases onHull i with left | right
      · rw [left]
        exact (pickSpec a ha).2 i
      · rw [right, eq]
        exact (pickSpec b hb).2 i
    have accepted := (coverExact (PEqualNP.Outside.L_lib_6548.pnpBits c)).mpr ⟨pick a, (pickSpec a ha).1, includes⟩
    rw [PEqualNP.Outside.L_lib_6548.pnpIndexBits, rejected] at accepted
    contradiction
  have lower := Finset.card_le_card_of_injOn pick (fun a ha => (pickSpec a ha).1) injective
  rw [PEqualNP.Outside.L_lib_6548.pnpPackingSize] at lower
  omega
