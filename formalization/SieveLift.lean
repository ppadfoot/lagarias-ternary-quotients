import SieveCore

open Finset Filter Topology
namespace Cantor.Sieve
noncomputable section
open Classical
variable {T q b p d n P : ℕ} {K : Finset ℕ}

/-- Every prime dividing this modulus is forbidden. -/
def Modulus (T : ℕ) (K : Finset ℕ) (P : ℕ) : Prop :=
  0 < P ∧ ∀ p : ℕ, p.Prime → p ∣ P → Forbidden T K p

theorem modulus_one (T : ℕ) (K : Finset ℕ) : Modulus T K 1 :=
  ⟨by decide,fun _ hp h => (hp.not_dvd_one h).elim⟩

theorem Modulus.extend (h : Modulus T K P) (hF : Forbidden T K p) :
    Modulus T K (p*P) := by
  refine ⟨Nat.mul_pos hF.1.pos h.1,?_⟩
  intro r hr hrp
  rcases hr.dvd_mul.mp hrp with div|div
  · rwa [(Nat.prime_dvd_prime_iff_eq hr hF.1).mp div]
  · exact h.2 r hr div

theorem Modulus.coprime (h : Modulus T K P) (hT : 3 ≤ T) : P.Coprime (base T) := by
  apply Nat.coprime_of_dvd
  intro p hp hd
  exact hp.coprime_iff_not_dvd.mp (new_coprime hT hp (h.2 p hp hd).2.1)

theorem Modulus.unit (h : Modulus T K P) (ok : Avoid T K q) : P.Coprime q :=
  Nat.coprime_of_dvd fun p hp hd => ok p (h.2 p hp hd)

def fresh (T : ℕ) (K : Finset ℕ) (P : ℕ) : Finset ℕ :=
  (range (P*base T)).filter (fun p => Forbidden T K p ∧ ¬ p ∣ P)

def multiples (N p : ℕ) := (Icc 1 (N/p)).image (fun j => p*j)

theorem covered (block : Blocks T K) (e : b ≡ initial T [MOD base T])
    (cop : P.Coprime d) (eq : b ≡ d [MOD P]) (lt : b < P*base T) :
    b ∈ (fresh T K P).biUnion (multiples (P*base T)) := by
  obtain ⟨hb,r⟩ := progression e
  have pos : 0 < b := by omega
  obtain ⟨p,hF,hpb⟩ := block b hb r
  have hp := hF.1
  have ple := Nat.le_of_dvd pos hpb
  have nd : ¬ p ∣ P := fun u =>
    hp.coprime_iff_not_dvd.mp (cop.of_dvd_left u) ((eq.dvd_iff u).mp hpb)
  refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (ple.trans_lt lt),hF,nd⟩,?_⟩
  exact mem_image.mpr ⟨b/p,mem_Icc.mpr ⟨Nat.div_pos ple hp.pos,
    Nat.div_le_div_right lt.le⟩,Nat.mul_div_cancel' hpb⟩

/-- Each unit has a distinct lift below P L which is a multiple of one
of the fresh primes. Here L = base T is fixed, independent of P. -/
theorem lifts (hT : 3 ≤ T) (block : Blocks T K) (h : Modulus T K P) :
    P.totient ≤ ∑ p ∈ fresh T K P, (P*base T)/p := by
  let c := h.coprime hT
  let f := fun a => (Nat.chineseRemainder c a (initial T)).val
  have ef (a : ℕ) : f a ≡ a [MOD P] ∧ f a ≡ initial T [MOD base T] :=
    (Nat.chineseRemainder c a (initial T)).property
  have lf (a : ℕ) : f a < P*base T :=
    Nat.chineseRemainder_lt_mul c a _ h.1.ne' (base_pos T).ne'
  calc
    P.totient ≤ #((fresh T K P).biUnion (multiples (P*base T))) := by
      rw [Nat.totient_eq_card_coprime]
      apply card_le_card_of_injOn f
      · intro a ha
        exact covered block (ef a).2 (mem_filter.mp ha).2 (ef a).1 (lf a)
      · intro a ha b hb eq
        have u := (ef a).1
        rw [eq] at u
        exact (u.symm.trans (ef b).1).eq_of_lt_of_lt
          (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
    _ ≤ ∑ p ∈ fresh T K P, #(multiples (P*base T) p) := card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      unfold multiples
      exact card_image_le.trans (by simp only [Nat.card_Icc, Nat.add_sub_cancel, le_refl])

def ratio (P : ℕ) : ℝ := P / (P.totient : ℝ)

theorem ratio_pos (hp : 0 < P) : 0 < ratio P := by
  have := Nat.totient_pos.mpr hp
  unfold ratio
  positivity

theorem ratio_mul (hP : 0 < P) (hp : p.Prime) (nd : ¬ p ∣ P) :
    ratio P + ratio P * (p : ℝ)⁻¹ ≤ ratio (p*P) := by
  have pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have big : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have pos' : 0 < (p : ℝ) - 1 := by linarith
  have sub : 1 + (p : ℝ)⁻¹ ≤ p / ((p : ℝ) - 1) := by
    field_simp
    apply (div_le_div_iff₀ pos pos').mpr
    linarith
  calc
    _ = ratio P * (1 + (p : ℝ)⁻¹) := by ring
    _ ≤ ratio P * (p / ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_left sub (ratio_pos hP).le
    _ = ratio (p*P) := by
      unfold ratio
      rw [Nat.totient_mul_of_prime_of_not_dvd hp nd,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_sub hp.one_lt.le,Nat.cast_one]
      rw [div_mul_div_comm, mul_comm (P : ℝ), mul_comm (P.totient : ℝ)]

theorem enlarge (S : Finset ℕ) (h : Modulus T K P)
    (hs : ∀ p ∈ S, Forbidden T K p ∧ ¬p ∣ P) :
    ∃ Q : ℕ, Modulus T K Q ∧
      ratio P + ratio P * (∑ p ∈ S, (p : ℝ)⁻¹) ≤ ratio Q := by
  induction S using Finset.induction_on generalizing P with
  | empty => exact ⟨P,h,by simp⟩
  | @insert p S out ih =>
    obtain ⟨hp,nd⟩ := hs p (mem_insert_self _ _)
    have fresh' : ∀ r ∈ S, Forbidden T K r ∧ ¬ r ∣ p*P := by
      intro r hr
      obtain ⟨hf,notdiv⟩ := hs r (mem_insert_of_mem hr)
      refine ⟨hf,fun d => ?_⟩
      rcases hf.1.dvd_mul.mp d with t|t
      · exact out (((Nat.prime_dvd_prime_iff_eq hf.1 hp.1).mp t) ▸ hr)
      · exact notdiv t
    obtain ⟨Q,hQ,u⟩ := ih (h.extend hp) fresh'
    refine ⟨Q,hQ,?_⟩
    rw [sum_insert out,mul_add,← add_assoc]
    have first := ratio_mul h.1 hp.1 nd
    have le : ratio P ≤ ratio (p*P) :=
      (le_add_of_nonneg_right (mul_nonneg (ratio_pos h.1).le (by positivity))).trans first
    exact (add_le_add first (mul_le_mul_of_nonneg_right le
      (sum_nonneg fun _ _ => by positivity))).trans u

theorem gain (hT : 3 ≤ T) (block : Blocks T K) (h : Modulus T K P) :
    ∃ Q : ℕ, Modulus T K Q ∧ ratio P + 1/(base T : ℝ) ≤ ratio Q := by
  obtain ⟨Q,hQ,le⟩ := enlarge (fresh T K P) h (fun p hp => (mem_filter.mp hp).2)
  refine ⟨Q,hQ,(add_le_add (le_refl _) ?_).trans le⟩
  have bound : (P.totient : ℝ) ≤ (P : ℝ) * base T * (∑ p ∈ fresh T K P, (p : ℝ)⁻¹) := by
    calc
      _ ≤ ((∑ p ∈ fresh T K P, (P*base T)/p : ℕ) : ℝ) := by
        exact_mod_cast lifts hT block h
      _ ≤ _ := by
        rw [Nat.cast_sum,Finset.mul_sum]
        apply sum_le_sum
        intro p _
        rw [← Nat.cast_mul,← div_eq_mul_inv]
        exact Nat.cast_div_le
  have hφ := Nat.totient_pos.mpr h.1
  have hL := base_pos T
  unfold ratio
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,mul_right_comm]
  exact bound

theorem large (hT : 3 ≤ T) (block : Blocks T K) (i : ℕ) :
    ∃ P : ℕ, Modulus T K P ∧ i/(base T : ℝ) ≤ ratio P := by
  induction i with
  | zero =>
    exact ⟨1,modulus_one T K,by simpa using (ratio_pos Nat.one_pos).le⟩
  | succ i ih =>
    obtain ⟨P,hP,h⟩ := ih
    obtain ⟨Q,hQ,u⟩ := gain hT block hP
    exact ⟨Q,hQ,by rw [Nat.cast_succ,add_div]; exact (add_le_add_right h _).trans u⟩

end
end Cantor.Sieve
