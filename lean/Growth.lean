import Padded

/-!
Integer inequalities for Section 4. Division on naturals rounds down.
The exponent E is exactly log₂ of the expanded leaf count.
-/
namespace Synchronization.Growth

theorem lapBounds (N : Nat) (hN : 62 ≤ N) :
    let n := (N-8)/18
    let L := n*(2^n-1)
    N*2^(N/18) ≤ 144*L ∧ 18*L ≤ N*2^(N/18) ∧
    2^(N/36) ≤ L ∧ L ≤ 2^(2*n) := by
  let n := (N-8)/18
  have hn : 3 ≤ n := by unfold n; omega
  have lo : N ≤ 36*n := by unfold n; omega
  have hi : 18*n ≤ N := by unfold n; omega
  have a : 2^(N/18) ≤ 2^(n+1) :=
    Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  rw [Nat.pow_succ] at a
  have b : 2^n ≤ 2^(N/18) := Nat.pow_le_pow_right (by decide) (by omega)
  have c : 2^(N/36) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have p : n < 2^n := Nat.lt_two_pow_self
  refine ⟨?_,?_,?_,?_⟩
  · calc
      N*2^(N/18) ≤ (36*n)*(4*(2^n-1)) := Nat.mul_le_mul lo (by omega)
      _ = (36*4)*(n*(2^n-1)) := by ac_rfl
      _ = 144*(n*(2^n-1)) := rfl
  · change 18*(n*(2^n-1)) ≤ _
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul hi (by omega)
  · calc
      2^(N/36) ≤ 2*(2^n-1) := by omega
      _ ≤ n*(2^n-1) := Nat.mul_le_mul_right _ (by omega)
  · calc
      n*(2^n-1) ≤ 2^n*2^n := Nat.mul_le_mul (Nat.le_of_lt p) (Nat.sub_le _ _)
      _ = 2^(2*n) := by rw [Nat.two_mul,Nat.pow_add]

theorem sandwich (N : Nat) (hN : 62 ≤ N) :
    let n := (N-8)/18
    let L := n*(2^n-1)
    let H := 4*L+6
    let E := 2*L+6
    let M := 2^E
    let scale := N*2^(N/18)
    (scale ≤ 36*H ∧ H ≤ scale) ∧
    (scale ≤ 72*E ∧ E ≤ scale) ∧
    (2^(N/36) ≤ H ∧ H ≤ 2^N) ∧
    (2^(N/36) ≤ E ∧ E ≤ 2^N) ∧
    (2^(2^(N/36)) ≤ M ∧ M ≤ 2^(2^N)) := by
  let n := (N-8)/18
  obtain ⟨lo,hi,ex,ey⟩ := lapBounds N hN
  have hp : 0 < 2^(N/36) := Nat.pow_pos (by decide)
  have h : 16*2^(2*n) ≤ 2^N := by
    change 2^4 * 2^(2*n) ≤ _
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  dsimp only
  unfold n at h
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The bounds apply to the minimizing tree of the padded algebra. -/
theorem witnessGrowth (N : Nat) (hN : 62 ≤ N) :
    let n := (N-8)/18
    let L := n*(2^n-1)
    let t := Witness.Term.finalTree L
    (2^(N/36) ≤ t.ht ∧ t.ht ≤ 2^N) ∧
    (2^(2^(N/36)) ≤ t.lf ∧ t.lf ≤ 2^(2^N)) := by
  dsimp only
  rw [(Witness.Term.final_costs _).1,(Witness.Term.final_costs _).2]
  obtain ⟨_,_,h,_,k⟩ := sandwich N hN
  exact ⟨h,k⟩

#print axioms sandwich
#print axioms witnessGrowth
end Synchronization.Growth
