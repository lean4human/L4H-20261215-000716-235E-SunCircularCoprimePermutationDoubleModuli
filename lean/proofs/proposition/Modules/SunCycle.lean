import Mathlib

namespace SunCycle

def Good (n x : ℕ) : Prop :=
  x.Coprime (2*n-1) ∧ x.Coprime (2*n+1)

private theorem gap_coprime {x y k d : ℕ}
    (eq : k*x + d = y ∨ y + d = k*x) (cop : d.Coprime y) : x.Coprime y := by
  have dx : x.gcd y ∣ k*x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have dy := Nat.gcd_dvd_right x y
  have dd : x.gcd y ∣ d := by
    rcases eq with h|h
    · have hg : y-k*x = d := by omega
      simpa only [hg] using Nat.dvd_sub dy dx
    · have hg : k*x-y = d := by omega
      simpa only [hg] using Nat.dvd_sub dx dy
  exact Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd dd dy)

private theorem coprime_three {a : ℕ} (h : a%3 ≠ 0) : (3 : ℕ).Coprime a :=
  (Nat.prime_three.coprime_iff_not_dvd).mpr (h ∘ Nat.dvd_iff_mod_eq_zero.mp)

private theorem coprime_two {a : ℕ} (h : a%2 = 1) : (2 : ℕ).Coprime a := by
  rw [Nat.coprime_two_left]
  exact ⟨a/2, by omega⟩

private theorem coprime_four {a : ℕ} (h : a%2 = 1) : (4 : ℕ).Coprime a :=
  (coprime_two h).pow_left 2

private theorem good_middle {n : ℕ} (hn : 0 < n) : Good n n :=
  ⟨gap_coprime (k:=2) (Or.inr (by omega)) (Nat.coprime_one_left _),
   gap_coprime (k:=2) (Or.inl (by omega)) (Nat.coprime_one_left _)⟩

private theorem good_after {n : ℕ} (hn : 0 < n) (hm : n%3 ≠ 2) : Good n (n+1) :=
  ⟨gap_coprime (k:=2) (Or.inr (by omega)) (coprime_three (by omega)),
   gap_coprime (k:=2) (Or.inr (by omega)) (Nat.coprime_one_left _)⟩

private theorem good_before {n : ℕ} (hn : 0 < n) (hm : n%3 = 2) : Good n (n-1) :=
  ⟨gap_coprime (k:=2) (Or.inl (by omega)) (Nat.coprime_one_left _),
   gap_coprime (k:=2) (Or.inl (by omega)) (coprime_three (by omega))⟩

private theorem good_double_sub {n : ℕ} (hn : 2 ≤ n) : Good n (2*n-3) :=
  ⟨gap_coprime (k:=1) (Or.inl (by omega)) (coprime_two (by omega)),
   gap_coprime (k:=1) (Or.inl (by omega)) (coprime_four (by omega))⟩

private theorem good_four {n : ℕ} (hn : 0 < n) : Good n 4 :=
  ⟨coprime_four (by omega), coprime_four (by omega)⟩

private theorem good_half_down {n : ℕ} (hn : 0 < n) (hm : n%3 = 2) : Good n (n/2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · exact ⟨gap_coprime (k:=4) (Or.inr (by omega)) (Nat.coprime_one_left _),
      gap_coprime (k:=4) (Or.inl (by omega)) (Nat.coprime_one_left _)⟩
  · exact ⟨gap_coprime (k:=4) (Or.inl (by omega)) (Nat.coprime_one_left _),
      gap_coprime (k:=4) (Or.inl (by omega)) (coprime_three (by omega))⟩

private theorem good_half_up {n : ℕ} (hn : 0 < n) (hm : n%3 ≠ 2) : Good n ((n+1)/2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · exact ⟨gap_coprime (k:=4) (Or.inr (by omega)) (Nat.coprime_one_left _),
      gap_coprime (k:=4) (Or.inl (by omega)) (Nat.coprime_one_left _)⟩
  · exact ⟨gap_coprime (k:=4) (Or.inr (by omega)) (coprime_three (by omega)),
      gap_coprime (k:=4) (Or.inr (by omega)) (Nat.coprime_one_left _)⟩

def zigValue (n i : ℕ) : ℕ := if i%2 = 0 then n-i/2 else i/2

private theorem zig_le {n i : ℕ} (h : i ≤ n) : zigValue n i ≤ n := by
  unfold zigValue
  split <;> omega

private theorem zig_inj {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : zigValue n i = zigValue n j) : i = j := by
  unfold zigValue at h
  split at h <;> split at h <;> omega

private theorem zig_edge {n i : ℕ} (hi : i < n) :
    zigValue n i + zigValue n (i+1) = if i%2 = 0 then n else n-1 := by
  unfold zigValue
  split <;> split <;> omega

private theorem zig_last (n : ℕ) : zigValue n n = n/2 := by
  unfold zigValue
  split <;> omega

def prefixAt : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 2
  | 6 => 3
  | i+7 => i+7

def prefixBack : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 5
  | 3 => 6
  | 4 => 4
  | 5 => 3
  | 6 => 2
  | i+7 => i+7

private theorem at_of_seven {i : ℕ} (h : 7 ≤ i) : prefixAt i = i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+7 := ⟨i-7, by omega⟩
  rfl

private theorem back_of_seven {i : ℕ} (h : 7 ≤ i) : prefixBack i = i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+7 := ⟨i-7, by omega⟩
  rfl

private theorem prefix_left : Function.LeftInverse prefixBack prefixAt := by
  intro i
  by_cases h : i < 7
  · interval_cases i <;> rfl
  · rw [at_of_seven (by omega), back_of_seven (by omega)]

private theorem prefix_le {n i : ℕ} (hn : 7 ≤ n) (hi : i ≤ n) : prefixAt i ≤ n := by
  by_cases h : i < 7
  · interval_cases i <;> dsimp [prefixAt] <;> omega
  · rwa [at_of_seven (by omega)]

def patched (n i : ℕ) : ℕ := zigValue n (prefixAt i)
def regular (n i : ℕ) : ℕ := n - zigValue n i

private theorem patch_edge {n i : ℕ} (hn : 8 ≤ n) (hm : n%3 = 2) (hi : i < n) :
    Good n (patched n i + patched n (i+1)) := by
  by_cases h : i < 7
  · interval_cases i
    · simpa [patched, prefixAt, zigValue] using good_middle (n:=n) (by omega)
    · convert good_double_sub (n:=n) (by omega) using 1 <;> simp [patched, prefixAt, zigValue] <;> omega
    · convert good_before (n:=n) (by omega) hm using 1 <;> simp [patched, prefixAt, zigValue] <;> omega
    · convert good_middle (n:=n) (by omega) using 1 <;> simp [patched, prefixAt, zigValue] <;> omega
    · convert good_double_sub (n:=n) (by omega) using 1 <;> simp [patched, prefixAt, zigValue] <;> omega
    · convert good_middle (n:=n) (by omega) using 1 <;> simp [patched, prefixAt, zigValue] <;> omega
    · simpa [patched, prefixAt, zigValue] using good_four (n:=n) (by omega)
  · unfold patched
    rw [at_of_seven (show 7 ≤ i by omega), at_of_seven (show 7 ≤ i+1 by omega), zig_edge hi]
    split
    · exact good_middle (by omega)
    · exact good_before (by omega) hm

private theorem regular_edge {n i : ℕ} (hn : 0 < n) (hm : n%3 ≠ 2) (hi : i < n) :
    Good n (regular n i + regular n (i+1)) := by
  have h₁ := zig_le (n:=n) (i:=i) (by omega)
  have h₂ := zig_le (n:=n) (i:=i+1) (by omega)
  have hsum := zig_edge hi
  unfold regular
  split at hsum
  · have heq : n - zigValue n i + (n - zigValue n (i+1)) = n := by omega
    rw [heq]
    exact good_middle hn
  · have heq : n - zigValue n i + (n - zigValue n (i+1)) = n+1 := by omega
    rw [heq]
    exact good_after hn hm

private def backward (n i : ℕ) : ℕ := if i = 0 then 0 else n+1-i

private theorem backward_le {n i : ℕ} (hi : i ≤ n) : backward n i ≤ n := by
  unfold backward
  split <;> omega

private theorem backward_injective {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : backward n i = backward n j) : i = j := by
  unfold backward at h
  split at h <;> split at h <;> omega

def HasCycle (n : ℕ) : Prop :=
  ∃ e : Fin (n+1) ≃ Fin (n+1), e 0 = 0 ∧ e (Fin.last n) = Fin.last n ∧
    ∀ i : Fin (n+1), Good n ((e i : ℕ) + (e (finRotate (n+1) i) : ℕ))

private theorem orient_cycle {n : ℕ} (hn : 0 < n) (path : ℕ → ℕ)
    (bounded : ∀ i ≤ n, path i ≤ n)
    (distinct : ∀ i j, i ≤ n → j ≤ n → path i = path j → i = j)
    (first : path 0 = 0) (second : path 1 = n)
    (edge : ∀ i < n, Good n (path i + path (i+1)))
    (closing : Good n (path n)) : HasCycle n := by
  let order (i : Fin (n+1)) : Fin (n+1) :=
    ⟨path (backward n i.val), Nat.lt_succ_of_le (bounded _ (backward_le (by omega)))⟩
  have injective : Function.Injective order := by
    intro i j eq
    apply Fin.ext
    have hᵢ : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hⱼ : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    exact backward_injective hᵢ hⱼ
      (distinct _ _ (backward_le hᵢ) (backward_le hⱼ) (congrArg Fin.val eq))
  let e := Equiv.ofBijective order ⟨injective, Finite.surjective_of_injective injective⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · apply Fin.ext
    change path (backward n 0) = 0
    simpa [backward] using first
  · apply Fin.ext
    change path (backward n n) = n
    have hb : backward n n = 1 := by simp [backward, hn.ne']
    rw [hb, second]
  · intro i
    change Good n (path (backward n i.val) + path (backward n (finRotate (n+1) i).val))
    by_cases hlast : i = Fin.last n
    · rw [hlast, finRotate_last]
      change Good n (path (backward n n) + path (backward n 0))
      have hb : backward n n = 1 := by simp [backward, hn.ne']
      rw [hb, show backward n 0 = 0 by simp [backward], first, second, Nat.add_zero]
      exact good_middle hn
    rw [coe_finRotate_of_ne_last hlast]
    have hi : i.val < n := by
      have hne : i.val ≠ n := fun he => hlast (Fin.ext (he.trans (Fin.val_last _).symm))
      have hsize := i.isLt
      omega
    by_cases hzero : i.val = 0
    · rw [hzero]
      have hb : backward n (0+1) = n := by simp [backward]
      simpa [hb, backward, first] using closing
    have ha : backward n i.val = n-i.val+1 := by simp [backward, hzero]; omega
    have hb : backward n (i.val+1) = n-i.val := by simp [backward]
    rw [ha, hb, Nat.add_comm]
    exact edge _ (by omega)

theorem cycle_regular {n : ℕ} (hn : 0 < n) (hm : n%3 ≠ 2) : HasCycle n := by
  refine orient_cycle hn (regular n) (fun _ _ => Nat.sub_le _ _)
    ?_ (by simp [regular, zigValue]) (by simp [regular, zigValue])
    (fun _ h => regular_edge hn hm h) ?_
  · intro i j hi hj he
    apply zig_inj hi hj
    have h₁ := zig_le hi
    have h₂ := zig_le hj
    unfold regular at he
    omega
  · have hv : regular n n = (n+1)/2 := by rw [regular, zig_last]; omega
    rw [hv]
    exact good_half_up hn hm

theorem cycle_patched {n : ℕ} (hn : 8 ≤ n) (hm : n%3 = 2) : HasCycle n := by
  refine orient_cycle (by omega) (patched n)
    (fun _ hi => zig_le (prefix_le (by omega) hi))
    ?_ (by simp [patched, prefixAt, zigValue]) (by simp [patched, prefixAt, zigValue])
    (fun _ h => patch_edge hn hm h) ?_
  · intro i j hi hj he
    exact prefix_left.injective (zig_inj (prefix_le (by omega) hi) (prefix_le (by omega) hj) he)
  · rw [patched, at_of_seven (by omega), zig_last]
    exact good_half_down (by omega) hm

theorem cycle_five : HasCycle 5 := by
  let e : Equiv.Perm (Fin 6) := Equiv.swap 2 4
  refine ⟨e, by decide, by decide, ?_⟩
  intro i
  unfold Good
  fin_cases i <;> decide

theorem all_cycles (n : ℕ) (hn : 0 < n) (h2 : n ≠ 2) : HasCycle n := by
  by_cases hm : n%3 = 2
  · by_cases h5 : n = 5
    · subst n; exact cycle_five
    · exact cycle_patched (by omega) hm
  · exact cycle_regular hn hm

end SunCycle
