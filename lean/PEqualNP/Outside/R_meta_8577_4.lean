import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem PEqualNP.Outside.R_meta_8577_4
    (hLift : ∀ (n : ℕ) (E : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) (C : Circuit),
      (∀ a b c d : Fin n, a ≠ b → c ≠ d →
        ¬((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) →
      (∀ p : Fin n, (p, π p) ∈ E) →
      PEqualNP.TopForm.IsAO2 (n + n) C →
      (∀ x : Fin (n + n) → Bool, circuitFun (n + n) C x =
        decide (∃ p l : Fin n, (p, l) ∈ E ∧ x (Fin.castAdd n p) = true ∧
          x (Fin.natAdd n l) = true)) →
      (let val := fun (x : Fin (n + n) → Bool) (w : ℕ) => (C.wires (List.ofFn x)).getD w false
       let lift := fun (R : Fin (n + n) → Bool) (neg : List (Fin (n + n) → Bool)) =>
         (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.and → val R a = true ∨ val R b = true) ∧
         (∀ j < C.size, ∀ a b : ℕ, (gateAt C j).inputs = [a, b] →
            (gateAt C j).op = GateOp.or → ∀ u ∈ [a, b], val R u = false →
              (val R a = true ∨ val R b = true) → ∀ y ∈ neg, val y u = false)
       lift (Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun _ => true))
           (List.ofFn fun p : Fin n => Fin.addCases (motive := fun _ => Bool)
             (fun q => decide (q = p)) (fun l => decide ((p, l) ∉ E))) ∨
       lift (Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false))
           (List.ofFn fun l : Fin n => Fin.addCases (motive := fun _ => Bool)
             (fun q => decide ((q, l) ∉ E)) (fun l' => decide (l' = l)))) →
      E.card + n ≤ C.size + 1)
    (hRest : ∀ (x1 : ℕ) (x2 : Finset (Fin x1 × Fin x1)) (x3 : Equiv.Perm (Fin x1))
      (x4 : PEqualNP.CircuitLowerBounds.Circuit), x1 + (1 : ℕ) < x2.card → x1 + x1 ≤ x4.size →
      (∀ (x7 x8 x9 x10 : Fin x1), x7 ≠ x8 → x9 ≠ x10 →
        ¬((x7, x9) ∈ x2 ∧ (x7, x10) ∈ x2 ∧ (x8, x9) ∈ x2 ∧ (x8, x10) ∈ x2)) →
      (∀ (x8 : Fin x1), (x8, x3 x8) ∈ x2) → PEqualNP.TopForm.IsAO2 (x1 + x1) x4 →
      (∀ (x10 : Fin (x1 + x1) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x1) x4 x10 =
        Decidable.decide (∃ (x11 : Fin x1) (x12 : Fin x1), (x11, x12) ∈ x2 ∧
          x10 (Fin.castAdd x1 x11) = Bool.true ∧ x10 (Fin.natAdd x1 x12) = Bool.true)) →
      ((∃ (x11 : Fin x1), ∀ (x12 : Fin x1), (x11, x12) ∈ x2 → x12 = x3 x11) ∨
        ∃ (x11 : Fin x1), ∀ (x12 : Fin x1), (x12, x11) ∈ x2 → x3 x12 = x11) →
      ¬(let val := fun (x : Fin (x1 + x1) → Bool) (w : ℕ) =>
            (x4.wires (List.ofFn x)).getD w false
        let lift := fun (R : Fin (x1 + x1) → Bool) (neg : List (Fin (x1 + x1) → Bool)) =>
          (∀ j < x4.size, ∀ a b : ℕ, (gateAt x4 j).inputs = [a, b] →
             (gateAt x4 j).op = GateOp.and → val R a = true ∨ val R b = true) ∧
          (∀ j < x4.size, ∀ a b : ℕ, (gateAt x4 j).inputs = [a, b] →
             (gateAt x4 j).op = GateOp.or → ∀ u ∈ [a, b], val R u = false →
               (val R a = true ∨ val R b = true) → ∀ y ∈ neg, val y u = false)
        lift (Fin.addCases (motive := fun _ => Bool) (fun _ => false) (fun _ => true))
            (List.ofFn fun p : Fin x1 => Fin.addCases (motive := fun _ => Bool)
              (fun q => decide (q = p)) (fun l => decide ((p, l) ∉ x2))) ∨
        lift (Fin.addCases (motive := fun _ => Bool) (fun _ => true) (fun _ => false))
            (List.ofFn fun l : Fin x1 => Fin.addCases (motive := fun _ => Bool)
              (fun q => decide ((q, l) ∉ x2)) (fun l' => decide (l' = l)))) →
      x2.card + x1 ≤ x4.size + (1 : ℕ)) :
    (∀ (x1 : ℕ) (x2 : Finset (Fin x1 × Fin x1)) (x3 : Equiv.Perm (Fin x1)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), x1 + (1 : ℕ) < x2.card → x1 + x1 ≤ x4.size → (∀ (x7 x8 x9 x10 : Fin x1), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x2 ∧ (x7, x10) ∈ x2 ∧ (x8, x9) ∈ x2 ∧ (x8, x10) ∈ x2)) → (∀ (x8 : Fin x1), (x8, x3 x8) ∈ x2) → PEqualNP.TopForm.IsAO2 (x1 + x1) x4 → (∀ (x10 : Fin (x1 + x1) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x1) x4 x10 = Decidable.decide (∃ (x11 : Fin x1) (x12 : Fin x1), (x11, x12) ∈ x2 ∧ x10 (Fin.castAdd x1 x11) = Bool.true ∧ x10 (Fin.natAdd x1 x12) = Bool.true)) → ((∃ (x11 : Fin x1), ∀ (x12 : Fin x1), (x11, x12) ∈ x2 → x12 = x3 x11) ∨ ∃ (x11 : Fin x1), ∀ (x12 : Fin x1), (x12, x11) ∈ x2 → x3 x12 = x11) → x2.card + x1 ≤ x4.size + (1 : ℕ)) := by
  intro x1 x2 x3 x4 h1 h2 h3 h4 h5 h6 h7
  exact (Classical.em _).elim (hLift x1 x2 x3 x4 h3 h4 h5 h6)
    (hRest x1 x2 x3 x4 h1 h2 h3 h4 h5 h6 h7)
