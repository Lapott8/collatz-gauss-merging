/-
  THE FAIR COIN WHILE WAITING (for the factor 8 of Conjecture B; Lemma 7.7 of the paper). Collatz on the Gaussian integers, map T.
  The file is theorem10.lean with its code unchanged (definitions and Theorems 4, 7, 10 already checked), followed by two new parts:
    the waiting lemma (waiting0, waiting_bridge, waiting1, waiting2, waiting3_unit, waiting3_count) and
    the unit, uniform and independent of the past, with the fair coin (unit_uniform, fair_coin_time, fair_coin).
  The factor 8 is not proved here (nor anywhere else).
  Lean 4.33, without Mathlib. To check it: lean fair_coin.lean
-/
/-
  THEOREM 10 (Theorem 5.1 of the paper). Collatz on the Gaussian integers, map T: T(z) = z/π if z is even, 3z + u(z) otherwise,
  with π = 1+i and u(z) the unit congruent to z modulo π³.
  For every distance d, the proportion of classes modulo π^k in which z and z+d merge tends to 1 as k → ∞.
  Lean 4.33, without Mathlib. To check it: lean theorem10.lean
  Final statements at the end: classes_ok (what the classes are), theorem10, and theorem10_paper, which
  uses the definition of f_k in the paper (merging decided with at most k digits).
  Structure: Theorem 7, clock, abstract tree (merging_certain), orbits digit by digit, function W
  that decreases on average (W_sup), bounded states (rag), final count.
-/
/-- Gaussian integers: re + im·i -/
@[ext] structure G where
  re : Int
  im : Int
deriving DecidableEq, Repr
namespace G
instance (n : Nat) : OfNat G n := ⟨⟨n,0⟩⟩
instance : NatCast G := ⟨fun n => ⟨n,0⟩⟩
instance : IntCast G := ⟨fun n => ⟨n,0⟩⟩
instance : Add G := ⟨fun a b => ⟨a.re+b.re, a.im+b.im⟩⟩
instance : Neg G := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub G := ⟨fun a b => ⟨a.re-b.re, a.im-b.im⟩⟩
instance : Mul G := ⟨fun a b => ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩⟩
@[simp] theorem re_0 : (0 : G).re = 0 := rfl
@[simp] theorem im_0 : (0 : G).im = 0 := rfl
@[simp] theorem re_1 : (1 : G).re = 1 := rfl
@[simp] theorem im_1 : (1 : G).im = 0 := rfl
@[simp] theorem re_2 : (2 : G).re = 2 := rfl
@[simp] theorem im_2 : (2 : G).im = 0 := rfl
@[simp] theorem re_3 : (3 : G).re = 3 := rfl
@[simp] theorem im_3 : (3 : G).im = 0 := rfl
@[simp] theorem natCast_re (n : Nat) : (n : G).re = n := rfl
@[simp] theorem natCast_im (n : Nat) : (n : G).im = 0 := rfl
@[simp] theorem add_re (a b : G) : (a+b).re = a.re+b.re := rfl
@[simp] theorem add_im (a b : G) : (a+b).im = a.im+b.im := rfl
@[simp] theorem sub_re (a b : G) : (a-b).re = a.re-b.re := rfl
@[simp] theorem sub_im (a b : G) : (a-b).im = a.im-b.im := rfl
@[simp] theorem neg_re (a : G) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : G) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : G) : (a*b).re = a.re*b.re-a.im*b.im := rfl
@[simp] theorem mul_im (a b : G) : (a*b).im = a.re*b.im+a.im*b.re := rfl
def npow (a : G) : Nat → G
  | 0 => 1
  | n+1 => npow a n * a
instance : HPow G Nat G := ⟨npow⟩
instance : SMul Nat G := ⟨fun n a => (n:G)*a⟩
instance : SMul Int G := ⟨fun n a => (n:G)*a⟩
instance : Lean.Grind.CommRing G where
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> omega
  add_assoc a b c := by ext <;> simp <;> omega
  mul_assoc a b c := by ext <;> simp <;> grind
  mul_one a := by ext <;> simp
  one_mul a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> grind
  right_distrib a b c := by ext <;> simp <;> grind
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  pow_zero a := rfl
  pow_succ a n := rfl
  neg_add_cancel a := by ext <;> simp <;> omega
  sub_eq_add_neg a b := by ext <;> simp <;> omega
  neg_zsmul i a := by
    ext
    · show (-i)*a.re - 0*a.im = -(i*a.re-0*a.im); grind
    · show (-i)*a.im + 0*a.re = -(i*a.im+0*a.re); grind
  mul_comm a b := by ext <;> simp <;> grind

/-- π = 1 + i -/
def p : G := ⟨1,1⟩
@[simp] theorem p_re : p.re = 1 := rfl
@[simp] theorem p_im : p.im = 1 := rfl
theorem p4 : p^4 = -4 := by decide
/-- z is divisible by π -/
def Even (z : G) : Prop := (z.re + z.im) % 2 = 0
instance (z : G) : Decidable (Even z) := inferInstanceAs (Decidable (_ = _))
/-- division by π (exact if z is even) -/
def halve (z : G) : G := ⟨(z.re+z.im)/2, (z.im-z.re)/2⟩
/-- the unit u(z): s = 1 if a+b ≡ 1 mod 4, otherwise -1; u = s if a is odd, s·i if b is odd -/
def u (z : G) : G :=
  let s : Int := if (z.re+z.im) % 4 = 1 then 1 else -1
  if z.re % 2 = 1 then ⟨s,0⟩ else ⟨0,s⟩
/-- the map T -/
def T (z : G) : G := if Even z then halve z else 3*z + u z
/-- division time: 3z+u if needed, then one division -/
def V (z : G) : G := if Even z then halve z else halve (3*z + u z)
/-- n steps of V -/
def Vn : Nat → G → G
  | 0, z => z
  | n+1, z => Vn n (V z)
/-- how many of the first n steps of V used 3z+u -/
def od : Nat → G → Nat
  | 0, _ => 0
  | n+1, z => (if Even z then 0 else 1) + od n (V z)
def Tn : Nat → G → G
  | 0, z => z
  | n+1, z => Tn n (T z)
/-- how many divisions in the first n steps of T -/
def dv : Nat → G → Nat
  | 0, _ => 0
  | n+1, z => (if Even z then 1 else 0) + dv n (T z)
def IsU (e : G) : Prop := e = 1 ∨ e = -1 ∨ e = ⟨0,1⟩ ∨ e = ⟨0,-1⟩
instance (e : G) : Decidable (IsU e) := inferInstanceAs (Decidable (_ ∨ _))
def nsq (z : G) : Int := z.re*z.re + z.im*z.im

theorem even_iff (z : G) : Even z ↔ ∃ t, z = p*t := by
  constructor
  · intro h; refine ⟨halve z, ?_⟩; unfold Even at h; ext <;> simp [halve] <;> omega
  · rintro ⟨t, rfl⟩; unfold Even; simp; omega
theorem dim_p (t : G) : halve (p*t) = t := by ext <;> simp [halve] <;> omega
theorem p_cancel {a b : G} (h : p*a = p*b) : a = b := by rw [← dim_p a, h, dim_p]
theorem V_even (t : G) : V (p*t) = t := by
  have : Even (p*t) := (even_iff _).2 ⟨t, rfl⟩
  simp [V, this, dim_p]
theorem isU_odd {e t : G} (h : IsU e) : ¬ Even (e + p*t) := by
  unfold Even; rcases h with h|h|h|h <;> subst h <;> simp <;> omega
theorem u_isU (z : G) : IsU (u z) := by
  unfold u IsU; simp only []; split <;> split <;> simp <;> decide
theorem u_spec {e : G} (t : G) (h : IsU e) : u (e + p^3*t) = e := by
  have h3 : p^3 = ⟨-2,2⟩ := by decide
  rw [h3]
  rcases h with h|h|h|h <;> subst h <;> unfold u <;> simp <;> (split <;> split <;> (ext <;> simp <;> omega))
theorem odd_form (z : G) (h : ¬ Even z) : ∃ t, z = u z + p^3*t := by
  have h3 : p^3 = ⟨-2,2⟩ := by decide
  rw [h3]
  refine ⟨⟨((z-u z).im-(z-u z).re)/4, -((z-u z).re+(z-u z).im)/4⟩, ?_⟩
  unfold Even at h
  unfold u; simp only []
  split <;> split <;> (ext <;> simp <;> omega)
theorem V_odd {e : G} (t : G) (h : IsU e) : V (e + p^3*t) = p^2*(3*t - p*e) := by
  have h1 : ¬ Even (e + p^3*t) := by
    have := isU_odd (t := p^2*t) h
    rwa [show p*(p^2*t) = p^3*t by grind] at this
  simp only [V, h1, if_false, u_spec t h]
  rw [show 3*(e+p^3*t)+e = p*(p^2*(3*t - p*e)) by have := p4; grind, dim_p]
theorem odd_not {e : G} (t : G) (h : IsU e) : ¬ Even (e + p^3*t) := by
  have := isU_odd (t := p^2*t) h
  rwa [show p*(p^2*t) = p^3*t by grind] at this
theorem even_yes (t : G) : Even (p*t) := (even_iff _).2 ⟨t, rfl⟩

theorem Vn_add (m n : Nat) (z : G) : Vn (m+n) z = Vn n (Vn m z) := by
  induction m generalizing z with
  | zero => simp [Vn]
  | succ m ih => rw [Nat.succ_add]; simp [Vn, ih]
theorem od_add (m n : Nat) (z : G) : od (m+n) z = od m z + od n (Vn m z) := by
  induction m generalizing z with
  | zero => simp [Vn, od]
  | succ m ih => rw [Nat.succ_add]; simp [Vn, od, ih]; omega
theorem Vn_pow (n : Nat) (t : G) : Vn n (p^n*t) = t ∧ od n (p^n*t) = 0 := by
  induction n generalizing t with
  | zero => simp [Vn, od]; grind
  | succ n ih =>
    have : p^(n+1)*t = p*(p^n*t) := by grind
    simp [Vn, od, this, V_even, even_yes, ih]
theorem Vn_one (z : G) : Vn 1 z = V z := rfl
theorem od_one (z : G) : od 1 z = if Even z then 0 else 1 := by simp [od]
/-- V and T: n steps of V are n + (number of 3z+u) steps of T, with n divisions -/
theorem Tn_add (m n : Nat) (z : G) : Tn (m+n) z = Tn n (Tn m z) := by
  induction m generalizing z with
  | zero => simp [Tn]
  | succ m ih => rw [Nat.succ_add]; simp [Tn, ih]
theorem T_odd_even (z : G) (h : ¬ Even z) : Even (T z) := by
  obtain ⟨t, ht⟩ := odd_form z h
  have hu := u_isU z
  simp only [T, h, if_false]
  rw [even_iff]
  refine ⟨p^2*(3*t - p*u z), ?_⟩
  have := p4
  generalize u z = e at *
  subst ht; grind
theorem Vn_Tn (n : Nat) (z : G) : Vn n z = Tn (n + od n z) z ∧ dv (n + od n z) z = n := by
  induction n generalizing z with
  | zero => simp [Vn, od, Tn, dv]
  | succ n ih =>
    by_cases h : Even z
    · have hV : V z = T z := by simp [V, T, h]
      simp only [Vn, od, h, if_true, hV]
      rw [show n+1+(0+od n (T z)) = (n + od n (T z))+1 by omega]
      simp only [Tn, dv, h, if_true, (ih (T z)).2]
      exact ⟨(ih (T z)).1, by omega⟩
    · have h2 := T_odd_even z h
      have hV : V z = T (T z) := by
        rw [show T (T z) = halve (T z) from if_pos h2]
        simp [V, T, h]
      simp only [Vn, od, h, if_false, hV]
      rw [show n+1+(1+od n (T (T z))) = (n + od n (T (T z)))+1+1 by omega]
      simp only [Tn, dv, h, h2, if_true, if_false, (ih (T (T z))).2]
      exact ⟨(ih _).1, by omega⟩

/-- Merging guaranteed on the whole class r mod π^K, for the pair (v, 3^k v + c):
    after N divisions the two numbers coincide and the counts of 3z+u steps differ by k. -/
def Fus (k : Nat) (c : G) (K : Nat) (r : G) : Prop :=
  ∃ N, ∀ t, Vn N (r + p^K*t) = Vn N (3^k*(r + p^K*t) + c) ∧
    od N (r + p^K*t) = k + od N (3^k*(r + p^K*t) + c)

theorem inv3 (m : Nat) : ∃ y s : G, 3*y = 1 + p^m*s := by
  induction m with
  | zero => exact ⟨0, -1, by grind⟩
  | succ m ih =>
    obtain ⟨y, s, h⟩ := ih
    refine ⟨y + p^m*s, -(p^3*s), ?_⟩
    have := p4; grind
theorem inv3q (q m : Nat) : ∃ y s : G, 3^q*y = 1 + p^m*s := by
  induction q with
  | zero => exact ⟨1, 0, by grind⟩
  | succ q ih =>
    obtain ⟨y, s, h⟩ := ih
    obtain ⟨y', s', h'⟩ := inv3 m
    refine ⟨y*y', s + s' + p^m*(s*s'), ?_⟩
    have : (3:G)^(q+1)*(y*y') = (3^q*y)*(3*y') := by grind
    rw [this, h, h']; grind

/-- gluing: the wanted class is reached by choosing the digits not read yet -/
theorem glue {k k' J j i q K' : Nat} {c c' r1 g r' x : G}
    (hK : i ≤ K') (hr : r' = g + p^i*x) (hF : Fus k' c' K' r')
    (hs : (∀ t, Vn j (r1+p^J*t) = g + p^i*(3^q*t) ∧
              Vn j (3^k*(r1+p^J*t)+c) = 3^k'*(g + p^i*(3^q*t)) + c' ∧
              od j (r1+p^J*t) + k' = k + od j (3^k*(r1+p^J*t)+c)) ∨
          (∀ t, Vn j (3^k*(r1+p^J*t)+c) = g + p^i*(3^q*t) ∧
              Vn j (r1+p^J*t) = 3^k'*(g + p^i*(3^q*t)) + c' ∧
              od j (r1+p^J*t) = k + k' + od j (3^k*(r1+p^J*t)+c))) :
    ∃ t0 s0, Fus k c (J + (K'-i)) (r1 + p^J*t0) ∧ g + p^i*(3^q*t0) = r' + p^K'*s0 := by
  obtain ⟨m, rfl⟩ : ∃ m, K' = i + m := ⟨K'-i, by omega⟩
  obtain ⟨y, s, hy⟩ := inv3q q m
  rw [show i + m - i = m by omega]
  have key : ∀ t, g + p^i*(3^q*(y*x + p^m*t)) = r' + p^(i+m)*(s*x + 3^q*t) := by
    intro t
    rw [show (3:G)^q*(y*x+p^m*t) = (3^q*y)*x + p^m*(3^q*t) by grind, hy, hr,
      show p^(i+m) = p^i*p^m by grind]
    grind
  refine ⟨y*x, s*x, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hF
    refine ⟨j+N, fun t => ?_⟩
    have e1 : r1 + p^J*(y*x) + p^(J+m)*t = r1 + p^J*(y*x + p^m*t) := by
      rw [show p^(J+m) = p^J*p^m by grind]; grind
    rw [e1]
    have h2 := hN (s*x + 3^q*t)
    rw [← key t] at h2
    rcases hs with hs | hs <;> obtain ⟨a, b, o⟩ := hs (y*x + p^m*t)
    · rw [Vn_add, Vn_add, od_add, od_add, a, b]
      exact ⟨h2.1, by omega⟩
    · rw [Vn_add, Vn_add, od_add, od_add, a, b]
      exact ⟨h2.1.symm, by omega⟩
  · have := key 0
    rw [show y*x + p^m*0 = y*x by grind] at this
    rw [this]; grind

theorem pow3 (k : Nat) : ∃ e q : G, (e = 1 ∨ e = -1) ∧ (3:G)^k = e - p^4*q := by
  induction k with
  | zero => exact ⟨1, 0, .inl rfl, by grind⟩
  | succ k ih =>
    obtain ⟨e, q, he, h⟩ := ih
    refine ⟨-e, 3*q + e, by grind, ?_⟩
    have : (3:G)^(k+1) = 3^k*3 := by grind
    rw [this, h]; have := p4; grind
theorem isU_neg {e : G} (h : IsU e) : IsU (-e) := by
  rcases h with h|h|h|h <;> subst h <;> decide
theorem isU_mul {a b : G} (ha : a = 1 ∨ a = -1) (h : IsU b) : IsU (a*b) := by
  rcases ha with ha|ha <;> subst ha <;> rcases h with h|h|h|h <;> subst h <;> decide

/-- three steps from an odd starting point -/
theorem V3_odd {e : G} (t : G) (h : IsU e) :
    Vn 3 (e + p^3*t) = 3*t - p*e ∧ od 3 (e + p^3*t) = 1 := by
  have a := V_odd t h
  have b := Vn_pow 2 (3*t - p*e)
  simp only [Vn, od] at *
  simp only [a, odd_not t h, if_false]
  exact ⟨b.1, by omega⟩

/-- c even: divide -/
theorem blockE {k K' : Nat} {c1 r' : G} (hF : Fus k c1 K' r') :
    ∃ t0 s0, Fus k (p*c1) (1+K') (p*t0) ∧ t0 = r' + p^K'*s0 := by
  have h := glue (k := k) (c := p*c1) (J := 1) (j := 1) (i := 0) (q := 0) (r1 := 0) (g := 0)
    (x := r') (Nat.zero_le _) (by grind) hF (.inl fun t => by
      have e1 : (0:G) + p^1*t = p*t := by grind
      have e2 : 3^k*(p*t) + p*c1 = p*(3^k*t + c1) := by grind
      simp only [e1, e2, Vn, od, V_even, even_yes, if_true]
      refine ⟨by grind, by grind, by omega⟩)
  obtain ⟨t0, s0, h1, h2⟩ := h
  refine ⟨t0, s0, ?_, by grind⟩
  rw [show p*t0 = 0 + p^1*t0 by grind]; simpa using h1

/-- c odd, level k+1: go down to level k -/
theorem blockO {k : Nat} {c : G} (hc : ¬ Even c) :
    ∃ e c', IsU e ∧ p^3*c' = c - 3^k*e ∧ ∀ K' r', Fus k c' K' r' → ∃ r, Fus (k+1) c (3+K') r := by
  obtain ⟨d, hd⟩ := odd_form c hc
  obtain ⟨a, q, ha, h3⟩ := pow3 (k+1)
  have hu := u_isU c
  generalize u c = f at *
  have he : IsU (-(a*f)) := isU_neg (isU_mul ha hu)
  have haa : a*a = 1 := by rcases ha with h|h <;> subst h <;> decide
  have hk : (3:G)^(k+1) = 3*3^k := by grind
  refine ⟨-(a*f), d + p*q*a*f - p*(3^k*(a*f)), he, ?_, ?_⟩
  · have := p4; subst hd; grind
  intro K' r' hF
  have h := glue (k := k+1) (c := c) (J := 3) (j := 3) (i := 0) (q := 1) (r1 := -(a*f))
    (g := -(p*(-(a*f)))) (x := r' + p*(-(a*f))) (Nat.zero_le _) (by grind) hF (.inl fun t => by
      have e2 : 3^(k+1)*(-(a*f)+p^3*t) + c = p^3*(3^(k+1)*t + d + p*q*a*f) := by
        have := p4
        have h5 : (3:G)^(k+1)*(-(a*f)) = -f + p^4*q*a*f := by rw [h3]; grind
        subst hd; grind
      have h1 := V3_odd t he
      have h2 := Vn_pow 3 (3^(k+1)*t + d + p*q*a*f)
      rw [e2, h1.1, h1.2, h2.1, h2.2]
      refine ⟨by grind, by rw [hk]; grind, by omega⟩)
  obtain ⟨t0, _, h1, _⟩ := h
  exact ⟨_, by simpa using h1⟩

/-- c = 0, level k: c becomes different from 0 -/
theorem blockZ (k : Nat) : ∃ a q : G, (a = 1 ∨ a = -1) ∧ (3:G)^k = a - p^4*q ∧
    ∀ K' r', Fus k (p*q) K' r' → ∃ r, Fus k 0 (3+K') r := by
  obtain ⟨a, q, ha, h3⟩ := pow3 k
  refine ⟨a, q, ha, h3, fun K' r' hF => ?_⟩
  have hU : IsU (1:G) := by decide
  have hA : IsU a := by rcases ha with h|h <;> subst h <;> decide
  have h := glue (k := k) (c := 0) (J := 3) (j := 3) (i := 0) (q := 1) (r1 := 1)
    (g := -p) (x := r' + p) (Nat.zero_le _) (by grind) hF (.inl fun t => by
      have e2 : (3:G)^k*(1+p^3*t) + 0 = a + p^3*(3^k*t - p*q) := by
        have : (3:G)^k*(1+p^3*t) = 3^k + p^3*(3^k*t) := by grind
        rw [this]; grind
      have h1 := V3_odd t hU
      have h2 := V3_odd (3^k*t - p*q) hA
      rw [e2, h1.1, h1.2, h2.1, h2.2]
      refine ⟨by grind, ?_, by omega⟩
      have := p4
      have h4 : a = 3^k + p^4*q := by rw [h3]; grind
      rw [h4]; grind)
  obtain ⟨t0, _, h1, _⟩ := h
  exact ⟨_, by simpa using h1⟩

/-! ### Norms -/
theorem nsq_mul (a b : G) : nsq (a*b) = nsq a * nsq b := by simp [nsq]; grind
theorem nsq_nonneg (a : G) : 0 ≤ nsq a := by
  have h : ∀ x : Int, 0 ≤ x*x := fun x => by
    rcases Int.le_total 0 x with h|h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have := h a.re; have := h a.im; unfold nsq; omega
theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  have := nsq_nonneg ⟨x,0⟩; simpa [nsq] using this
theorem nsq_sub_le (a b : G) : nsq (a-b) ≤ 2*nsq a + 2*nsq b := by
  have h := nsq_nonneg (a+b)
  have : nsq (a-b) + nsq (a+b) = 2*nsq a + 2*nsq b := by simp [nsq]; grind
  omega
theorem nsq_eq_zero {a : G} (h : nsq a = 0) : a = 0 := by
  have h1 := sq_nonneg a.re; have h2 := sq_nonneg a.im
  unfold nsq at h
  have h3 : a.re*a.re = 0 := by omega
  have h4 : a.im*a.im = 0 := by omega
  have := Int.mul_eq_zero.1 h3; have := Int.mul_eq_zero.1 h4
  ext <;> simp <;> omega
/-- |z|² as a natural number -/
def nn (z : G) : Nat := (nsq z).toNat
theorem nn_cast (z : G) : (nn z : Int) = nsq z := Int.toNat_of_nonneg (nsq_nonneg z)
theorem nn_mul (a b : G) : nn (a*b) = nn a * nn b := by
  have := nsq_mul a b; rw [← nn_cast, ← nn_cast, ← nn_cast] at this; exact_mod_cast this
theorem nn_sub_le (a b : G) : nn (a-b) ≤ 2*nn a + 2*nn b := by
  have := nsq_sub_le a b; rw [← nn_cast, ← nn_cast, ← nn_cast] at this; omega
theorem nn_pos {a : G} (h : a ≠ 0) : 1 ≤ nn a := by
  rcases Nat.eq_zero_or_pos (nn a) with h0|h0
  · exact absurd (nsq_eq_zero (by rw [← nn_cast, h0]; rfl)) h
  · exact h0
theorem nn_U {e : G} (h : IsU e) : nn e = 1 := by
  rcases h with h|h|h|h <;> subst h <;> decide
theorem nn_pow (a : G) (n : Nat) : nn (a^n) = (nn a)^n := by
  induction n with
  | zero => show nn 1 = 1; decide
  | succ n ih => rw [show a^(n+1) = a^n*a from rfl, nn_mul, ih, Nat.pow_succ]
theorem nn_p : nn p = 2 := by decide
theorem nn_3 : nn 3 = 9 := by decide

theorem factor (z : G) (hz : z ≠ 0) : ∃ (M : Nat) (S : G), z = p^M*S ∧ ¬ Even S := by
  generalize hn : nn z = n
  induction n using Nat.strongRecOn generalizing z with
  | _ n ih =>
    by_cases h : Even z
    · obtain ⟨t, ht⟩ := (even_iff z).1 h
      have ht0 : t ≠ 0 := by rintro rfl; apply hz; rw [ht]; grind
      have h1 := nn_mul p t
      rw [← ht, nn_p, hn] at h1
      obtain ⟨M, S, h2, h3⟩ := ih (nn t) (by have := nn_pos ht0; omega) t ht0 rfl
      exact ⟨M+1, S, by rw [ht, h2]; grind, h3⟩
    · exact ⟨0, z, by grind, h⟩

theorem chooseU (S : G) (h : ¬ Even S) :
    ∃ e R, IsU e ∧ S = e + p*R ∧ 2*nn R + 1 ≤ nn S := by
  have main : ∀ e, IsU e → nsq (S - e) + 1 ≤ nsq S → ∃ e R, IsU e ∧ S = e + p*R ∧ 2*nn R + 1 ≤ nn S := by
    intro e he hb
    have hp : Even (S - e) := by
      unfold Even at *
      rcases he with h1|h1|h1|h1 <;> subst h1 <;> simp <;> omega
    obtain ⟨R, hR⟩ := (even_iff _).1 hp
    refine ⟨e, R, he, by rw [← hR]; grind, ?_⟩
    have h2 := nn_mul p R
    rw [nn_p, ← hR] at h2
    have h3 := nn_cast (S-e); have h4 := nn_cast S
    omega
  have hodd : S.re ≠ 0 ∨ S.im ≠ 0 := by unfold Even at h; omega
  have k1 : nsq (S - 1) = nsq S - 2*S.re + 1 := by simp [nsq]; grind
  have k2 : nsq (S - (-1)) = nsq S + 2*S.re + 1 := by simp [nsq]; grind
  have k3 : nsq (S - ⟨0,1⟩) = nsq S - 2*S.im + 1 := by simp [nsq]; grind
  have k4 : nsq (S - ⟨0,-1⟩) = nsq S + 2*S.im + 1 := by simp [nsq]; grind
  by_cases a1 : 1 ≤ S.re
  · exact main 1 (by decide) (by omega)
  by_cases a2 : S.re ≤ -1
  · exact main (-1) (by decide) (by omega)
  by_cases a3 : 1 ≤ S.im
  · exact main ⟨0,1⟩ (by decide) (by omega)
  · exact main ⟨0,-1⟩ (by decide) (by omega)

theorem nn_3du (d f : G) (hf : IsU f) : nn (3*d + f) ≤ 12*nn d + 4 := by
  have h1 := nn_cast (3*d+f); have h2 := nn_cast d
  have e1 := sq_nonneg (d.re-1); have e2 := sq_nonneg (d.re+1)
  have e3 := sq_nonneg (d.im-1); have e4 := sq_nonneg (d.im+1)
  have e5 := sq_nonneg d.re; have e6 := sq_nonneg d.im
  have : nsq (3*d+f) ≤ 12*nsq d + 4 := by
    rcases hf with h|h|h|h <;> subst h <;> simp [nsq] <;> grind
  omega

theorem aux1 (M : Nat) (e t : G) : p^(M+3)*e + p^(M+3+3)*t = p^(M+3)*(e + p^3*t) := by grind
theorem aux2 (M : Nat) (w f δ : G) : p^(M+3)*w + (f + p^3*δ) = f + p^3*(δ + p^M*w) := by grind
theorem aux3 (M : Nat) (w f δ : G) : 3*(δ + p^M*w) - p*f = (3*δ - p*f) + 3*(p^M*w) := by grind
theorem aux4 (M : Nat) (e t R : G) : p^2*(p^M*(e+p*R) + 3*(p^M*(e+p^3*t))) =
    p^(M+2)*(p*(p^2*(3*t - p*e) + R)) := by
  have h : p*(p^2*(3*t - p*e)) = 3*p^3*t - p^4*e := by grind
  have h2 : p*(p^2*(3*t - p*e) + R) = p*(p^2*(3*t - p*e)) + p*R := by grind
  rw [h2, h, p4]; grind
/-- one reduction round at level 0, d odd (reduction lemma) -/
theorem round_step (d : G) (hd : ¬ Even d) :
    ∃ N e R, 3 ≤ N ∧ IsU e ∧ 2^N*(2*nn R + 1) ≤ 12*nn d + 4 ∧
    ∀ t, Vn (N+1) (p^N*e + p^(N+3)*t) = p^2*(3*t - p*e) ∧
         Vn (N+1) (p^N*e + p^(N+3)*t + d) = p^2*(3*t - p*e) + R ∧
         od (N+1) (p^N*e + p^(N+3)*t) = 1 ∧ od (N+1) (p^N*e + p^(N+3)*t + d) = 1 := by
  obtain ⟨δ, hδ⟩ := odd_form d hd
  have hf := u_isU d
  generalize u d = f at *
  have h0 : 3*δ - p*f ≠ 0 := by
    intro h
    have h1 := congrArg G.re h; have h2 := congrArg G.im h
    rcases hf with h|h|h|h <;> subst h <;> simp at h1 h2 <;> omega
  obtain ⟨M, S, hS, hSo⟩ := factor _ h0
  obtain ⟨e, R, he, hR, hb⟩ := chooseU S hSo
  have h3d : 3*d + f = p^(M+3)*S := by
    have : p^(M+3)*S = p^3*(p^M*S) := by grind
    rw [this, ← hS, hδ, show 3*(f+p^3*δ)+f = 3*(p^3*δ) - (-4)*f by clear hS; grind, ← p4]; clear hS; grind
  refine ⟨M+3, e, R, by omega, he, ?_, fun t => ?_⟩
  · have h1 := nn_3du d f hf
    rw [h3d, nn_mul, nn_pow, nn_p] at h1
    exact Nat.le_trans (Nat.mul_le_mul_left _ hb) h1
  have e1 : p^(M+3)*e + p^(M+3+3)*t = p^(M+3)*(e + p^3*t) := aux1 M e t
  have a1 := Vn_pow (M+3) (e + p^3*t)
  have a2 := V_odd t he
  have a3 := odd_not t he
  have e2 : p^(M+3)*(e + p^3*t) + d = f + p^3*(δ + p^M*(e+p^3*t)) := by
    have := aux2 M (e+p^3*t) f δ; rwa [← hδ] at this
  have b1 := V_odd (δ + p^M*(e+p^3*t)) hf
  have b2 := odd_not (δ + p^M*(e+p^3*t)) hf
  have e3 : p^2*(3*(δ + p^M*(e+p^3*t)) - p*f) = p^(M+2)*(p*(p^2*(3*t - p*e) + R)) := by
    rw [aux3, hS, hR]; exact aux4 M e t R
  have b3 := Vn_pow (M+2) (p*(p^2*(3*t - p*e) + R))
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Vn_add, a1.1]; exact a2
  · rw [show M+3+1 = 1+((M+2)+1) by omega, Vn_add, Vn_add]
    simp only [Vn_one, b1, e3, b3.1, V_even]
  · rw [od_add, a1.1, a1.2]; simp [od, a3]
  · rw [show M+3+1 = 1+((M+2)+1) by omega, od_add, od_add]
    simp only [Vn_one, od_one, b1, b2, e3, b3.1, b3.2, even_yes, if_true, if_false]

theorem num1 {N r D : Nat} (hN : 3 ≤ N) (h : 2^N*(2*r+1) ≤ 12*D+4) :
    2^(N+1)*r^10 ≤ D^10 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = 3+m := ⟨N-3, by omega⟩
  have h2 : 1 ≤ 2^m := Nat.one_le_two_pow
  have e : 2^(3+m) = 8*2^m := by rw [Nat.pow_add]
  have e' : 2^(3+m+1) = 16*2^m := by rw [Nat.pow_succ, e]; omega
  rw [e] at h; rw [e']
  generalize 2^m = X at *
  have h3 : 16*X*r ≤ 12*D := by
    have : 8*X*(2*r+1) = 16*X*r + 8*X := by grind
    omega
  have h4 := Nat.pow_le_pow_left h3 10
  have h5 : 16^9 ≤ (16*X)^9 := Nat.pow_le_pow_left (by omega) 9
  have h6 : (16*X*r)^10 = (16*X)^9*(16*X*r^10) := by grind
  have h7 : (12*D)^10 = 12^10*D^10 := by grind
  rw [h6, h7] at h4
  have h8 := Nat.mul_le_mul_right (16*X*r^10) h5
  have h9 : 12^10*D^10 ≤ 16^9*D^10 := Nat.mul_le_mul_right _ (by decide)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h8 (Nat.le_trans h4 h9)) (by decide)

/-- Level 0, with the explicit bound 2^K ≤ 2^7·|d|^20 -/
theorem level_zero (d : G) (hd0 : d ≠ 0) :
    ∃ K ρ, 3 ≤ K ∧ 2^K ≤ 2^7*(nn d)^10 ∧ Fus 0 d K (p^3*ρ) := by
  generalize hn : nn d = n
  induction n using Nat.strongRecOn generalizing d with
  | _ n ih =>
    have hpos := nn_pos hd0
    by_cases h : Even d
    · obtain ⟨d1, hd1⟩ := (even_iff d).1 h
      have ht0 : d1 ≠ 0 := by rintro rfl; apply hd0; rw [hd1]; grind
      have h1 := nn_mul p d1
      rw [← hd1, nn_p, hn] at h1
      obtain ⟨K, ρ, h2, h3, h4⟩ := ih (nn d1) (by have := nn_pos ht0; omega) d1 ht0 rfl
      obtain ⟨t0, s0, h5, h6⟩ := blockE h4
      obtain ⟨m, rfl⟩ : ∃ m, K = 3+m := ⟨K-3, by omega⟩
      refine ⟨1+(3+m), p*(ρ + p^m*s0), by omega, ?_, ?_⟩
      · rw [h1, Nat.pow_add, show (2*nn d1)^10 = 2^10*(nn d1)^10 by grind]
        have := Nat.zero_le ((nn d1)^10)
        omega
      · rw [hd1, show p^3*(p*(ρ+p^m*s0)) = p*t0 by rw [h6]; grind]; exact h5
    · obtain ⟨N, e, R, hN, he, hb, hs⟩ := round_step d h
      rw [hn] at hb
      obtain ⟨m, rfl⟩ : ∃ m, N = 3+m := ⟨N-3, by omega⟩
      by_cases hR : R = 0
      · subst hR
        refine ⟨3+m+3, p^m*e, by omega, ?_, 3+m+1, fun t => ?_⟩
        · have h7 : nn (0:G) = 0 := by decide
          rw [h7] at hb
          have h8 : n^1 ≤ n^10 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_one] at h8
          rw [Nat.pow_add 2 (3+m) 3]
          omega
        · obtain ⟨a, b, c, g⟩ := hs t
          have e1 : p^3*(p^m*e) = p^(3+m)*e := by grind
          have e2 : ∀ x : G, 3^0*x + d = x + d := fun x => by grind
          rw [e1, e2, a, b, c, g]
          exact ⟨by grind, by omega⟩
      · have hr1 := nn_pos hR
        have hlt : nn R < n := by
          have h2 : 1 ≤ 2^m := Nat.one_le_two_pow
          have e : 2^(3+m) = 8*2^m := by rw [Nat.pow_add]
          have : 8*(2*nn R+1) ≤ 2^(3+m)*(2*nn R+1) := Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨K, ρ, h2, h3, h4⟩ := ih (nn R) hlt R hR rfl
        have hg := glue (k := 0) (c := d) (J := 3+m+3) (j := 3+m+1) (i := 2) (q := 1)
          (r1 := p^(3+m)*e) (g := -(p^3*e)) (x := p*ρ + p*e) (by omega) (by grind) h4
          (.inl fun t => by
            obtain ⟨a, b, c, g⟩ := hs t
            have e2 : ∀ x : G, 3^0*x + d = x + d := fun x => by grind
            rw [e2, a, b, c, g]
            exact ⟨by grind, by grind, by omega⟩)
        obtain ⟨t0, _, h5, _⟩ := hg
        refine ⟨3+m+3+(K-2), p^m*e + p^(m+3)*t0, by omega, ?_, ?_⟩
        · have := num1 hN hb
          rw [show 3+m+3+(K-2) = (3+m+1)+K by omega, Nat.pow_add]
          have h9 := Nat.mul_le_mul_left (2^(3+m+1)) h3
          have h10 : 2^(3+m+1)*(2^7*nn R^10) = 2^7*(2^(3+m+1)*nn R^10) := by grind
          omega
        · rw [show p^3*(p^m*e + p^(m+3)*t0) = p^(3+m)*e + p^(3+m+3)*t0 by grind]; exact h5

/-! ### All levels -/
def Q (k B : Nat) : Nat := 7 + 10*B + k*(B+6)

theorem log_bound {K n B : Nat} (h : 2^K ≤ 2^7*n^10) (hn : n ≤ 2^B) : K ≤ 7 + 10*B := by
  have h1 := Nat.pow_le_pow_left hn 10
  have h2 : (2^B)^10 = 2^(10*B) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have h3 : 2^K ≤ 2^(7+10*B) := by rw [Nat.pow_add, ← h2]; omega
  exact (Nat.pow_le_pow_iff_right (by omega)).1 h3

/-- from every pair (v, 3^k v + c), with no pending digits, merging is reached -/
theorem clean_state (B k : Nat) (hk : 9^k ≤ 2^B) (c : G) (hc : nn c ≤ 2^B) :
    ∃ K r, K ≤ Q k B ∧ Fus k c K r := by
  induction k generalizing c with
  | zero =>
    by_cases h : c = 0
    · subst h
      refine ⟨0, 0, by omega, 0, fun t => ⟨?_, ?_⟩⟩
      · simp only [Vn]; grind
      · simp [od]
    · obtain ⟨K, ρ, _, h2, h3⟩ := level_zero c h
      exact ⟨K, _, by have := log_bound h2 hc; unfold Q; omega, h3⟩
  | succ k ih =>
    have hk' : 9*9^k ≤ 2^B := by rw [Nat.pow_succ] at hk; omega
    have ih := fun c hc => ih (by omega) c hc
    have hodd : ∀ c, ¬ Even c → nn c ≤ 2^B → ∃ K r, K ≤ 3 + Q k B ∧ Fus (k+1) c K r := by
      intro c ho h1
      obtain ⟨e, c', he, hc', hF⟩ := blockO (k := k) ho
      have h5 := nn_sub_le c (3^k*e)
      rw [← hc', nn_mul, nn_mul, nn_pow, nn_pow, nn_p, nn_3, nn_U he] at h5
      obtain ⟨K', r', h7, h8⟩ := ih c' (by omega)
      obtain ⟨r, h9⟩ := hF K' r' h8
      exact ⟨_, r, by omega, h9⟩
    have main : ∀ b, b ≤ B → ∀ c, c ≠ 0 → nn c ≤ 2^b →
        ∃ K r, K ≤ b + 3 + Q k B ∧ Fus (k+1) c K r := by
      intro b
      induction b with
      | zero =>
        intro _ c h0 h1
        have ho : ¬ Even c := by
          intro h
          obtain ⟨c1, h2⟩ := (even_iff c).1 h
          have h3 : c1 ≠ 0 := by rintro rfl; apply h0; rw [h2]; grind
          have h4 := nn_mul p c1
          rw [← h2, nn_p] at h4
          have := nn_pos h3; omega
        have h6 : 1 ≤ 2^B := Nat.one_le_two_pow
        obtain ⟨K, r, h7, h8⟩ := hodd c ho (by omega)
        exact ⟨K, r, by omega, h8⟩
      | succ b ihb =>
        intro hb c h0 h1
        by_cases h : Even c
        · obtain ⟨c1, h2⟩ := (even_iff c).1 h
          have h3 : c1 ≠ 0 := by rintro rfl; apply h0; rw [h2]; grind
          have h4 := nn_mul p c1
          rw [← h2, nn_p] at h4
          obtain ⟨K, r, h7, h8⟩ := ihb (by omega) c1 h3 (by rw [Nat.pow_succ] at h1; omega)
          obtain ⟨t0, _, h9, _⟩ := blockE h8
          exact ⟨1+K, p*t0, by omega, by rw [h2]; exact h9⟩
        · obtain ⟨K, r, h7, h8⟩ := hodd c h (Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hb))
          exact ⟨K, r, by omega, h8⟩
    have hQ : Q (k+1) B = Q k B + B + 6 := by unfold Q; grind
    by_cases h : c = 0
    · subst h
      obtain ⟨a, q, ha, h3, hF⟩ := blockZ (k+1)
      have hA : IsU a := by rcases ha with h|h <;> subst h <;> decide
      have h4 : 4*q = 3^(k+1) - a := by rw [h3, p4]; grind
      have h5 := nn_sub_le (3^(k+1)) a
      have n4 : nn 4 = 16 := by decide
      rw [← h4, nn_mul, nn_pow, nn_3, nn_U hA, n4, Nat.pow_succ] at h5
      have h6 : p*q ≠ 0 := by
        intro h
        have hq : q = 0 := p_cancel (a := q) (b := 0) (by rw [h]; grind)
        have h7 : (3:G)^(k+1) = a := by rw [h3, hq]; grind
        have h8 := congrArg nn h7
        rw [nn_pow, nn_3, nn_U hA, Nat.pow_succ] at h8
        omega
      have h1 : 1 ≤ 9^k := Nat.one_le_pow _ _ (by omega)
      obtain ⟨K, r, h7, h8⟩ := main B (Nat.le_refl _) (p*q) h6 (by rw [nn_mul, nn_p]; omega)
      obtain ⟨r2, h9⟩ := hF K r h8
      exact ⟨_, r2, by omega, h9⟩
    · obtain ⟨K, r, h7, h8⟩ := main B (Nat.le_refl _) c h hc
      exact ⟨K, r, by omega, h8⟩

/-! ### Digits already read -/
/-- From every pair (v, 3^k v + c), whatever the first j digits r of v are, one can go on until
    merging, reading K digits in all. -/
def Abs (k : Nat) (c : G) (j : Nat) (r : G) (L : Nat) : Prop :=
  ∃ K r' x, j ≤ K ∧ K ≤ L ∧ r' = r + p^j*x ∧ Fus k c K r'

/-- form of V on a class with i+3 known digits -/
theorem V_class (i : Nat) (r : G) : ∃ g q, (q = 0 ∨ q = 1) ∧
    (∀ t, V (r + p^(i+3)*t) = g + p^(i+2)*(3^q*t) ∧ (if Even (r + p^(i+3)*t) then 0 else 1) = q) ∧
    (q = 0 → r = p*g) ∧ (q = 1 → ∃ e, IsU e ∧ p*g = 3*r + e ∧ ∃ h, g = p^2*h) := by
  by_cases h : Even r
  · obtain ⟨g, hg⟩ := (even_iff r).1 h
    refine ⟨g, 0, .inl rfl, fun t => ?_, fun _ => hg, by omega⟩
    have : r + p^(i+3)*t = p*(g + p^(i+2)*t) := by rw [hg]; grind
    rw [this]; simp only [V_even, even_yes, if_true]
    exact ⟨by grind, trivial⟩
  · obtain ⟨g, hg⟩ := odd_form r h
    have hu := u_isU r
    generalize u r = e at *
    refine ⟨p^2*(3*g - p*e), 1, .inr rfl, fun t => ?_, by omega, fun _ => ⟨e, hu, ?_, _, rfl⟩⟩
    · have : r + p^(i+3)*t = e + p^3*(g + p^i*t) := by rw [hg]; grind
      rw [this]; simp only [V_odd _ hu, odd_not _ hu, if_false]
      exact ⟨by grind, trivial⟩
    · have := p4; rw [hg]; grind

/-- size bound after one step -/
theorem size_bound {k B : Nat} {c c' x y : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (hx : nn x ≤ 1) (hy : nn y ≤ 9^k) (h : p*c' = 3*c + x + y ∨ p*c' = c + x + y) :
    nn c' ≤ 2^(B+5) := by
  have h1 : ∀ a b : G, nn (a+b) ≤ 2*nn a + 2*nn b := fun a b => by
    have := nn_sub_le a (-b)
    have e : nn (-b) = nn b := by simp [nn, nsq, Int.neg_mul_neg]
    rw [e, show a - -b = a + b by grind] at this; exact this
  have h2 := h1 (3*c+x) y; have h3 := h1 (3*c) x
  have h4 := h1 (c+x) y; have h5 := h1 c x
  rw [nn_mul, nn_3] at h3
  have h0 : 1 ≤ 2^B := Nat.one_le_two_pow
  rw [Nat.pow_add]
  rcases h with h|h <;> have h6 := congrArg nn h <;> rw [nn_mul, nn_p] at h6 <;> omega

theorem nn_neg (a : G) : nn (-a) = nn a := by simp [nn, nsq, Int.neg_mul_neg]
theorem pow9_mono {a b B : Nat} (h : a ≤ b) (hb : 9^b ≤ 2^B) : 9^a ≤ 2^B :=
  Nat.le_trans (Nat.pow_le_pow_right (by omega) h) hb
theorem Q_mono {k k' B B' : Nat} (h : k ≤ k') (h' : B ≤ B') : Q k B ≤ Q k' B' := by
  unfold Q; have := Nat.mul_le_mul h (Nat.add_le_add_right h' 6); omega
theorem Abs.mono {k c j r L L'} (h : Abs k c j r L) (hl : L ≤ L') : Abs k c j r L' := by
  obtain ⟨K, r', x, h1, h2, h3⟩ := h; exact ⟨K, r', x, h1, by omega, h3⟩

/-- One V step when at least 3 digits are known: i+2 stay known. The new pair (r', 3^k' r' + c')
    is the pair (V v, V w), possibly swapped. -/
theorem known_step {k B i : Nat} {c r : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B) :
    ∃ k' c' r', k' ≤ k+1 ∧ nn c' ≤ 2^(B+5) ∧
      ((r' = V r ∧ 3^k'*r' + c' = V (3^k*r + c)) ∨ (r' = V (3^k*r + c) ∧ 3^k'*r' + c' = V r)) ∧
      ∀ L, Abs k' c' (i+2) r' L → Abs k c (i+3) r (L+1) := by
  obtain ⟨g, q, hq, hv, g0, g1⟩ := V_class i r
  obtain ⟨h, q', hq', hw, h0, h1⟩ := V_class i (3^k*r + c)
  have hw' : ∀ t, 3^k*(r + p^(i+3)*t) + c = (3^k*r + c) + p^(i+3)*(3^k*t) := fun t => by grind
  have hg : V r = g := by have := (hv 0).1; rwa [show r + p^(i+3)*0 = r by grind, show g + p^(i+2)*(3^q*0) = g by grind] at this
  have hh : V (3^k*r+c) = h := by
    have := (hw 0).1
    rwa [show 3^k*r + c + p^(i+3)*0 = 3^k*r+c by grind, show h + p^(i+2)*(3^q'*0) = h by grind] at this
  have fine : ∀ {k' c' r'}, (∀ K' x, i+2 ≤ K' → Fus k' c' K' (r' + p^(i+2)*x) →
      ∃ t0 s0, Fus k c (i+3+(K'-(i+2))) (r + p^(i+3)*t0) ∧ s0 = (0:G)) →
      ∀ L, Abs k' c' (i+2) r' L → Abs k c (i+3) r (L+1) := by
    intro k' c' r' H L ⟨K', r2, x, a1, a2, a3, a4⟩
    subst a3
    obtain ⟨t0, _, b1, _⟩ := H K' x a1 a4
    exact ⟨_, _, t0, by omega, by omega, rfl, b1⟩
  have n0 : nn 0 ≤ 1 := by decide
  have n0k : nn 0 ≤ 9^k := Nat.zero_le _
  by_cases hsw : k = 0 ∧ q = 1 ∧ q' = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hsw
    refine ⟨1, g - 3*h, h, by omega, ?_, .inr ⟨hh.symm, by rw [hg]; grind⟩, ?_⟩
    · obtain ⟨e, he, h2, _⟩ := g1 rfl
      have h3 := h0 rfl
      rw [← nn_neg]
      refine size_bound (x := -e) (y := 0) hk hc (by rw [nn_neg, nn_U he]; omega) n0k (.inl ?_)
      have : p*(-(g-3*h)) = 3*(p*h) - p*g := by grind
      rw [this, h2, ← h3]; grind
    · refine fine fun K' x hK hF => ?_
      obtain ⟨t0, _, b, _⟩ := glue (k := 0) (c := c) (J := i+3) (j := 1) (i := i+2) (q := 0) (r1 := r)
        (g := h) (x := x) hK rfl hF (.inr fun t => by
          have a1 := hv t; have a2 := hw (3^0*t)
          rw [hw', Vn_one, Vn_one, od_one, od_one, a1.1, a1.2, a2.1, a2.2]
          exact ⟨by grind, by grind, by omega⟩)
      exact ⟨t0, 0, b, rfl⟩
  · obtain ⟨k', hk'⟩ : ∃ k', k' + q = k + q' := ⟨k + q' - q, by omega⟩
    have hpow : (3:G)^k'*3^q = 3^k*3^q' := by
      have : (3:G)^(k'+q) = 3^(k+q') := by rw [hk']
      grind
    refine ⟨k', h - 3^k'*g, g, by omega, ?_, .inl ⟨hg.symm, by rw [hh]; grind⟩, ?_⟩
    · have e0 : p*(h - 3^k'*g) = p*h - 3^k'*(p*g) := by grind
      rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
      · obtain rfl : k' = k := by omega
        refine size_bound (x := 0) (y := 0) hk hc n0 n0k (.inr ?_)
        rw [e0, ← h0 rfl, ← g0 rfl]; grind
      · obtain rfl : k' = k+1 := by omega
        obtain ⟨e, he, h2, _⟩ := h1 rfl
        refine size_bound (x := e) (y := 0) hk hc (by rw [nn_U he]; omega) n0k (.inl ?_)
        rw [e0, h2, ← g0 rfl]; grind
      · obtain ⟨e, he, h2, _⟩ := g1 rfl
        refine size_bound (x := 0) (y := -(3^k'*e)) hk hc n0 ?_ (.inr ?_)
        · rw [nn_neg, nn_mul, nn_pow, nn_3, nn_U he, Nat.mul_one]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        · obtain rfl : k = k'+1 := by omega
          rw [e0, h2, ← h0 rfl]; grind
      · obtain rfl : k' = k := by omega
        obtain ⟨e, he, h2, _⟩ := g1 rfl
        obtain ⟨f, hf, h3, _⟩ := h1 rfl
        refine size_bound (x := f) (y := -(3^k'*e)) hk hc (by rw [nn_U hf]; omega) ?_ (.inl ?_)
        · rw [nn_neg, nn_mul, nn_pow, nn_3, nn_U he, Nat.mul_one]; exact Nat.le_refl _
        · rw [e0, h2, h3]; grind
    · refine fine fun K' x hK hF => ?_
      obtain ⟨t0, _, b, _⟩ := glue (k := k) (c := c) (J := i+3) (j := 1) (i := i+2) (q := q) (r1 := r)
        (g := g) (x := x) hK rfl hF (.inl fun t => by
          have a1 := hv t; have a2 := hw (3^k*t)
          rw [hw', Vn_one, Vn_one, od_one, od_one, a1.1, a1.2, a2.1, a2.2]
          refine ⟨rfl, ?_, by omega⟩
          have : 3^k'*(g + p^(i+2)*(3^q*t)) = 3^k'*g + p^(i+2)*((3^k'*3^q)*t) := by grind
          rw [this, hpow]; grind)
      exact ⟨t0, 0, b, rfl⟩

theorem even_cases (z : G) : (∃ a, z = p*a) ∨ (¬ Even z ∧ ∃ a, V z = p^2*a) := by
  by_cases h : Even z
  · exact .inl ((even_iff z).1 h)
  · obtain ⟨g, hg⟩ := odd_form z h
    exact .inr ⟨h, _, by rw [hg]; exact V_odd g (u_isU z)⟩

/-- choice of the third digit (y), then one step -/
theorem known_step2 {k B : Nat} {c r : G} (y : G) (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B) (P : G → G → Prop)
    (hP : ∀ a b, P a b → P b a)
    (h : P (V (r + p^2*y)) (V (3^k*r + c + p^2*(3^k*y)))) :
    ∃ k' c' r', k' ≤ k+1 ∧ nn c' ≤ 2^(B+5) ∧ P r' (3^k'*r' + c') ∧
      ∀ L, Abs k' c' 2 r' L → Abs k c 2 r (L+1) := by
  obtain ⟨k', c', r', h1, h2, h3, h4⟩ := known_step (i := 0) (r := r + p^2*y) hk hc
  rw [show 3^k*(r+p^2*y) + c = 3^k*r + c + p^2*(3^k*y) by grind] at h3
  refine ⟨k', c', r', h1, h2, ?_, fun L hL => ?_⟩
  · rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [b, a]; exact h
    · rw [b, a]; exact hP _ _ h
  · obtain ⟨K, r2, x, a1, a2, a3, a4⟩ := h4 L hL
    exact ⟨K, r2, y + p*x, by omega, a2, by rw [a3]; grind, a4⟩

theorem k9 {k k' B : Nat} (h : k' ≤ k+1) (hk : 9^k ≤ 2^B) : 9^k' ≤ 2^(B+5) := by
  refine pow9_mono h ?_
  rw [Nat.pow_succ, Nat.pow_add]; omega

theorem case2 {k B : Nat} {c r : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (h : (∃ a, r = p^2*a) ∧ ∃ b, 3^k*r + c = p^2*b) : Abs k c 2 r (2 + Q k B) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  have hc2 : c = p^2*(b - 3^k*a) := by
    have : p^2*(b - 3^k*a) = p^2*b - 3^k*(p^2*a) := by grind
    rw [this, ← hb, ← ha]; grind
  generalize b - 3^k*a = c2 at hc2
  have hs : nn c2 ≤ 2^B := by
    have := nn_mul (p^2) c2
    rw [← hc2, nn_pow, nn_p] at this; omega
  obtain ⟨K, r', h1, h2⟩ := clean_state B k hk c2 hs
  obtain ⟨t0, _, h3, _⟩ := glue (k := k) (c := c) (J := 2) (j := 2) (i := 0) (q := 0) (r1 := 0)
    (g := 0) (x := r') (Nat.zero_le _) (by grind) h2 (.inl fun t => by
      have e1 : (0:G) + p^2*t = p^2*t := by grind
      have e2 : 3^k*(p^2*t) + c = p^2*(3^k*t + c2) := by rw [hc2]; grind
      have a1 := Vn_pow 2 t; have a2 := Vn_pow 2 (3^k*t + c2)
      rw [e1, e2, a1.1, a1.2, a2.1, a2.2]
      exact ⟨by grind, by grind, by omega⟩)
  exact ⟨_, _, t0 - a, by omega, by omega, by rw [ha]; grind, h3⟩

/-- a digit that can always be completed: 1 + 3^k is even -/
theorem complete_digit (k : Nat) (a : G) : ∃ b, a + 3^k*a = p*b := by
  obtain ⟨e, q, he, h⟩ := pow3 k
  rcases he with rfl | rfl
  · refine ⟨-(p^3*a) + -(p^3*q*a) - p*(p*(p*a))*0 + (1 + p^4 - p^4)*0 + ((⟨1,-1⟩:G) + p^3)*a, ?_⟩
    have h2 : p*(⟨1,-1⟩:G) = 2 := by decide
    rw [h]; grind
  · exact ⟨-(p^3*q*a), by rw [h]; grind⟩

def Mixed (r w : G) : Prop := (¬ Even r ∧ ∃ a, w = p^2*a) ∨ (¬ Even w ∧ ∃ a, r = p^2*a)

theorem case1 {k B : Nat} {c r : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (h : Mixed r (3^k*r + c)) : Abs k c 2 r (3 + Q (k+1) (B+5)) := by
  have odd2 : ∀ z y : G, ¬ Even z → ∃ a, V (z + p^2*y) = p^2*a := by
    intro z y hz
    rcases even_cases (z + p^2*y) with ⟨a, ha⟩ | ⟨_, h⟩
    · exact absurd ((even_iff z).2 ⟨a - p*y, by
        have : p*(a - p*y) = p*a - p^2*y := by grind
        rw [this, ← ha]; grind⟩) hz
    · exact h
  have fin : ∀ y, (∃ a, V (r + p^2*y) = p^2*a) ∧ (∃ b, V (3^k*r + c + p^2*(3^k*y)) = p^2*b) →
      Abs k c 2 r (3 + Q (k+1) (B+5)) := by
    intro y hy
    obtain ⟨k', c', r', h1, h2, h3, h4⟩ := known_step2 y hk hc
      (fun a b => (∃ x, a = p^2*x) ∧ ∃ x, b = p^2*x) (fun a b h => ⟨h.2, h.1⟩) hy
    refine (h4 _ (case2 (k9 h1 hk) h2 h3)).mono ?_
    have := Q_mono h1 (Nat.le_refl (B+5)); omega
  rcases h with ⟨h1, a, ha⟩ | ⟨h1, a, ha⟩
  · refine fin a ⟨odd2 _ _ h1, ?_⟩
    obtain ⟨b, hb⟩ := complete_digit k a
    refine ⟨b, ?_⟩
    rw [ha, show p^2*a + p^2*(3^k*a) = p*(p*(a + 3^k*a)) by grind, V_even, hb]; grind
  · refine fin a ⟨⟨(⟨1,-1⟩:G)*a, ?_⟩, odd2 _ _ h1⟩
    have h2 : (2:G) = p*(⟨1,-1⟩:G) := by decide
    rw [ha, show p^2*a + p^2*a = p*(p*(2*a)) by grind, V_even, h2]; grind

theorem case0 {k B : Nat} {c r : G} (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (h : ¬ Even r ∨ ¬ Even (3^k*r + c)) : Abs k c 2 r (4 + Q (k+2) (B+10)) := by
  have z1 : r + p^2*0 = r := by grind
  have z2 : 3^k*r + c + p^2*(3^k*0) = 3^k*r + c := by grind
  have two : (∃ a, V r = p^2*a) ∧ (∃ b, V (3^k*r + c) = p^2*b) → Abs k c 2 r (4 + Q (k+2) (B+10)) := by
    intro hy
    obtain ⟨k', c', r', h1, h2, h3, h4⟩ := known_step2 0 hk hc
      (fun a b => (∃ x, a = p^2*x) ∧ ∃ x, b = p^2*x) (fun a b h => ⟨h.2, h.1⟩) (by rw [z1, z2]; exact hy)
    refine (h4 _ (case2 (k9 h1 hk) h2 h3)).mono ?_
    have := Q_mono (show k' ≤ k+2 by omega) (show B+5 ≤ B+10 by omega); omega
  have one : Mixed (V r) (V (3^k*r + c)) → Abs k c 2 r (4 + Q (k+2) (B+10)) := by
    intro hy
    obtain ⟨k', c', r', h1, h2, h3, h4⟩ := known_step2 0 hk hc Mixed (fun a b h => h.symm)
      (by rw [z1, z2]; exact hy)
    refine (h4 _ (case1 (k9 h1 hk) h2 h3)).mono ?_
    have := Q_mono (show k'+1 ≤ k+2 by omega) (show B+5+5 ≤ B+10 by omega); omega
  rcases even_cases r with ⟨a, ha⟩ | ⟨h1, h1'⟩ <;> rcases even_cases (3^k*r + c) with ⟨b, hb⟩ | ⟨h2, h2'⟩
  · exact absurd h (by rw [hb, ha]; simp [even_yes])
  · by_cases hp : Even a
    · obtain ⟨a', rfl⟩ := (even_iff a).1 hp
      refine (case1 hk hc (.inr ⟨h2, a', by rw [ha]; grind⟩)).mono ?_
      have := Q_mono (show k+1 ≤ k+2 by omega) (show B+5 ≤ B+10 by omega); omega
    · exact one (.inl ⟨by rw [ha, V_even]; exact hp, h2'⟩)
  · by_cases hp : Even b
    · obtain ⟨b', rfl⟩ := (even_iff b).1 hp
      refine (case1 hk hc (.inl ⟨h1, b', by rw [hb]; grind⟩)).mono ?_
      have := Q_mono (show k+1 ≤ k+2 by omega) (show B+5 ≤ B+10 by omega); omega
    · exact one (.inr ⟨by rw [hb, V_even]; exact hp, h1'⟩)
  · exact two ⟨h1', h2'⟩

/-- any two known digits -/
theorem two_digits {k B : Nat} {c : G} (r : G) (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B) :
    Abs k c 2 r (5 + Q (k+3) (B+15)) := by
  by_cases h : ¬ Even r ∨ ¬ Even (3^k*r + c)
  · refine (case0 hk hc h).mono ?_
    have := Q_mono (show k+2 ≤ k+3 by omega) (show B+10 ≤ B+15 by omega); omega
  · have h1 : Even r := Decidable.byContradiction fun x => h (.inl x)
    have h2 : Even (3^k*r + c) := Decidable.byContradiction fun x => h (.inr x)
    obtain ⟨a, ha⟩ := (even_iff _).1 h1
    obtain ⟨b, hb⟩ := (even_iff _).1 h2
    by_cases h3 : Even a ∧ Even b
    · obtain ⟨a', rfl⟩ := (even_iff _).1 h3.1
      obtain ⟨b', rfl⟩ := (even_iff _).1 h3.2
      refine (case2 hk hc ⟨⟨a', by rw [ha]; grind⟩, b', by rw [hb]; grind⟩).mono ?_
      have := Q_mono (show k ≤ k+3 by omega) (show B ≤ B+15 by omega); omega
    · obtain ⟨k', c', r', g1, g2, g3, g4⟩ := known_step2 0 hk hc (fun a b => ¬ Even a ∨ ¬ Even b)
        (fun a b h => h.symm) (by
          rw [show r + p^2*0 = p*a by rw [ha]; grind,
            show 3^k*r + c + p^2*(3^k*0) = p*b by rw [hb]; grind, V_even, V_even]
          exact Decidable.not_and_iff_or_not.1 h3)
      refine (g4 _ (case0 (k9 g1 hk) g2 g3)).mono ?_
      have := Q_mono (show k'+2 ≤ k+3 by omega) (show B+5+10 ≤ B+15 by omega); omega

/-- any j+2 known digits -/
theorem digits (j : Nat) {k B : Nat} {c : G} (r : G) (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B) :
    Abs k c (j+2) r (j + 5 + Q (k+j+3) (B+5*j+15)) := by
  induction j generalizing k B c r with
  | zero => exact (two_digits r hk hc).mono (by simp)
  | succ j ih =>
    obtain ⟨k', c', r', h1, h2, _, h4⟩ := known_step (i := j) (r := r) hk hc
    refine (h4 _ (ih r' (k9 h1 hk) h2)).mono ?_
    have := Q_mono (show k'+j+3 ≤ k+(j+1)+3 by omega) (show B+5+5*j+15 ≤ B+5*(j+1)+15 by omega)
    omega

/-! ## Theorem 7 -/

/-- **Theorem 7 (a).** For every distance d ≠ 0 there is a class r modulo π^K such that, for every z in
    the class, z and z + d merge: same number n of T steps, same number of divisions.
    K ≤ 7 + 20·log₂|d|, written as 2^K ≤ 2^7·(|d|²)^10. -/
theorem theorem7a (d : G) (hd : d ≠ 0) :
    ∃ (K : Nat) (r : G), 2^K ≤ 2^7*(nn d)^10 ∧
      ∀ t : G, ∃ n, Tn n (r + p^K*t) = Tn n (r + p^K*t + d) ∧
        dv n (r + p^K*t) = dv n (r + p^K*t + d) := by
  obtain ⟨K, ρ, _, h1, N, h2⟩ := level_zero d hd
  refine ⟨K, p^3*ρ, h1, fun t => ?_⟩
  obtain ⟨a, b⟩ := h2 t
  have e : ∀ x : G, 3^0*x + d = x + d := fun x => by grind
  rw [e] at a b
  have h3 := Vn_Tn N (p^3*ρ + p^K*t)
  have h4 := Vn_Tn N (p^3*ρ + p^K*t + d)
  refine ⟨N + od N (p^3*ρ + p^K*t), ?_, ?_⟩
  · rw [← h3.1, a, h4.1, b, Nat.zero_add]
  · rw [h3.2, b, Nat.zero_add, h4.2]

/-- **Theorem 7 (b).** For every level k, every c and every choice r of the first j ≤ 2 digits of v (the
    pending digits), the next digits can be chosen so that v and 3^k v + c merge: after N divisions they
    coincide, and the first orbit has made k more 3z+u steps than the other one (so the powers of 3
    balance). B is any exponent with |c|² ≤ 2^B and 9^k ≤ 2^B. -/
theorem theorem7b (k B : Nat) (c : G) (hk : 9^k ≤ 2^B) (hc : nn c ≤ 2^B)
    (j : Nat) (hj : j ≤ 2) (r : G) :
    ∃ (K : Nat) (r' x : G), j ≤ K ∧ K ≤ 162 + 10*B + (k+3)*(B+21) ∧ r' = r + p^j*x ∧
      ∃ N, ∀ t : G, Vn N (r' + p^K*t) = Vn N (3^k*(r' + p^K*t) + c) ∧
        od N (r' + p^K*t) = k + od N (3^k*(r' + p^K*t) + c) := by
  obtain ⟨K, r', x, h1, h2, h3, h4⟩ := two_digits r hk hc
  refine ⟨K, r', p^(2-j)*x, by omega, by unfold Q at h2; rw [show B+15+6 = B+21 by omega] at h2; omega, ?_, h4⟩
  have : p^2 = p^j*p^(2-j) := by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals decide
  rw [h3, this]; grind

/-- **Theorem 7 (b), strong form.** The same with any number of digits already fixed: the starting points
    that lead to merging are dense, from every pair. -/
theorem theorem7b_dense (k : Nat) (c : G) (j : Nat) (r : G) :
    ∃ (K : Nat) (r' x : G), r' = r + p^j*x ∧
      ∃ N, ∀ t : G, Vn N (r' + p^K*t) = Vn N (3^k*(r' + p^K*t) + c) ∧
        od N (r' + p^K*t) = k + od N (3^k*(r' + p^K*t) + c) := by
  have h9 : 9^k ≤ 2^(4*k + nn c) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hc : nn c ≤ 2^(4*k + nn c) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨K, r', x, _, _, h3, h4⟩ := digits j r h9 hc
  exact ⟨K, r', p^2*x, by rw [h3]; grind, h4⟩

/-! Checks of the definition on the examples in the working notes -/
example : Tn 3 ⟨9,12⟩ = ⟨18,-14⟩ ∧ Tn 3 ⟨10,12⟩ = ⟨18,-14⟩ := by decide
example : u ⟨1,0⟩ = 1 ∧ u ⟨3,0⟩ = -1 ∧ u ⟨0,1⟩ = ⟨0,1⟩ := by decide
end G

namespace G
/-- v(z) = n: z is p^n times an odd number -/
def Val (n : Nat) (z : G) : Prop := ∃ s, z = p^n*s ∧ ¬ Even s
/-- v(z) ≥ n (z = 0 included) -/
def ValGe (n : Nat) (z : G) : Prop := ∃ s, z = p^n*s

theorem odd_mul {a b : G} (ha : ¬ Even a) (hb : ¬ Even b) : ¬ Even (a*b) := by
  obtain ⟨s, hs⟩ := odd_form a ha; obtain ⟨t, ht⟩ := odd_form b hb
  have hu := u_isU a; have hw := u_isU b
  generalize u a = e at *; generalize u b = f at *
  have h : IsU (e*f) := by
    rcases hu with h|h|h|h <;> rcases hw with h'|h'|h'|h' <;> subst h <;> subst h' <;> decide
  rw [show a*b = e*f + p^3*(e*t + f*s + p^3*(s*t)) by rw [hs, ht]; grind]
  exact odd_not _ h
theorem odd_U {e : G} (h : IsU e) : ¬ Even e := by rcases h with h|h|h|h <;> subst h <;> decide
theorem odd_3 : ¬ Even (3:G) := by decide
theorem odd_add {a : G} (h : ¬ Even a) (t : G) : ¬ Even (a + p*t) := by
  unfold Even at *; simp; omega

/-- ordinary integers inside G -/
def R (n : Int) : G := ⟨n, 0⟩
theorem R3 (k : Nat) : (3:G)^k = R (3^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show (3:G)^(k+1) = 3^k*3 from rfl, ih]; ext <;> simp [R, Int.pow_succ]
theorem R1 (k : Nat) : (-1:G)^k = R ((-1)^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show (-1:G)^(k+1) = (-1)^k*(-1) from rfl, ih]; ext <;> simp [R, Int.pow_succ]
theorem R_sub (a b : Int) : R a - R b = R (a-b) := by ext <;> simp [R]
theorem R_add (a b : Int) : R a + R b = R (a+b) := by ext <;> simp [R]
/-- 2^a times an odd number has v = 2a -/
theorem Val_R (a : Nat) (o : Int) (ho : o % 2 = 1) : Val (2*a) (R (2^a*o)) := by
  induction a with
  | zero => exact ⟨R o, by rw [Int.pow_zero, Int.one_mul]; grind, by unfold Even R; simp; omega⟩
  | succ a ih =>
    obtain ⟨s, h1, h2⟩ := ih
    refine ⟨(⟨0,-1⟩:G)*s, ?_, odd_mul (by decide) h2⟩
    have h3 : R (2^(a+1)*o) = p^2*⟨0,-1⟩*R (2^a*o) := by
      rw [show p^2*(⟨0,-1⟩:G) = 2 by decide]; ext <;> simp [R, Int.pow_succ]; grind
    rw [h3, h1]; generalize (⟨0,-1⟩:G) = w; grind

theorem mod9 (m : Nat) : (9:Int)^(2*m+1) % 16 = 9 := by
  induction m with
  | zero => decide
  | succ m ih => rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, Int.pow_succ, Int.pow_succ]; omega
theorem mod3 (m : Nat) : (3:Int)^(2*m) % 8 = 1 ∧ (3:Int)^(2*m+1) % 8 = 3 := by
  induction m with
  | zero => decide
  | succ m ih => rw [show 2*(m+1) = 2*m+1+1 by omega, Int.pow_succ, Int.pow_succ]; omega
theorem neg1 (m : Nat) : (-1:Int)^(2*m) = 1 ∧ (-1:Int)^(2*m+1) = -1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [show 2*(m+1) = 2*m+1+1 by omega, Int.pow_succ, Int.pow_succ]; omega
/-- 3^(2^(j+1) q) - 1 = 2^(j+3) times an odd number, q odd -/
theorem lte (j m : Nat) : ∃ o : Int, 3^(2^(j+1)*(2*m+1)) - 1 = 2^(j+3)*o ∧ o % 2 = 1 := by
  induction j with
  | zero =>
    have h := mod9 m
    have e : (3:Int)^(2^(0+1)*(2*m+1)) = 9^(2*m+1) := by rw [Int.pow_mul]; rfl
    rw [e]
    exact ⟨(9^(2*m+1)-1)/8, by omega, by omega⟩
  | succ j ih =>
    obtain ⟨o, h1, h2⟩ := ih
    have e : (3:Int)^(2^(j+1+1)*(2*m+1)) = 3^(2^(j+1)*(2*m+1)) * 3^(2^(j+1)*(2*m+1)) := by
      rw [← Int.pow_add]; congr 1; rw [Nat.pow_succ]; grind
    have h8 := (mod3 (2^j*(2*m+1))).1
    rw [show 2*(2^j*(2*m+1)) = 2^(j+1)*(2*m+1) by rw [Nat.pow_succ]; grind] at h8
    rw [e]
    generalize (3:Int)^(2^(j+1)*(2*m+1)) = x at *
    obtain ⟨y, hy⟩ : ∃ y, x + 1 = 2*(2*y+1) := ⟨(x+1)/4, by omega⟩
    refine ⟨o*(2*y+1), ?_, ?_⟩
    · have : x*x - 1 = (x-1)*(x+1) := by grind
      rw [this, h1, hy, show j+1+3 = j+3+1 by omega, Int.pow_succ (2:Int) (j+3)]; grind
    · rw [Int.mul_emod, h2]; omega

/-- **(1), k odd**: v((-1)^k - 3^k) = 4 -/
theorem clock1_odd (m : Nat) : Val 4 ((-1:G)^(2*m+1) - 3^(2*m+1)) := by
  rw [R1, R3, R_sub, (neg1 m).2]
  have h := (mod3 m).2
  rw [show (-1:Int) - 3^(2*m+1) = 2^2*((-1 - 3^(2*m+1))/4) by omega]
  exact Val_R 2 _ (by omega)
/-- **(1), k even**: k = 2^j·q with q odd and j ≥ 1 (that is j = v₂(k)): v((-1)^k - 3^k) = 4 + 2j -/
theorem clock1_even (j k q : Nat) (hj : 1 ≤ j) (hq : q % 2 = 1) (hk : k = 2^j*q) :
    Val (4 + 2*j) ((-1:G)^k - 3^k) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, q = 2*m+1 := ⟨q/2, by omega⟩
  obtain ⟨o, h1, h2⟩ := lte i m
  have hn := (neg1 (2^i*(2*m+1))).1
  rw [show 2*(2^i*(2*m+1)) = 2^(i+1)*(2*m+1) by rw [Nat.pow_succ]; grind] at hn
  subst hk
  rw [R1, R3, R_sub, hn, show 4 + 2*(i+1) = 2*(i+3) by omega]
  generalize (3:Int)^(2^(i+1)*(2*m+1)) = x at *
  rw [show 1 - x = 2^(i+3)*(-o) by rw [Int.mul_neg, ← h1]; omega]
  exact Val_R _ _ (by omega)
/-- **(1), h**: v((-1)^k + 3^k) = 2 for every k ≥ 0 -/
theorem clock1_h (k : Nat) : Val 2 ((-1:G)^k + 3^k) := by
  rw [R1, R3, R_add]
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2*m ∨ k = 2*m+1 := ⟨k/2, by omega⟩
  · have h := (mod3 m).1; rw [(neg1 m).1]
    rw [show (1:Int) + 3^(2*m) = 2^1*((1 + 3^(2*m))/2) by omega]
    exact Val_R 1 _ (by omega)
  · have h := (mod3 m).2; rw [(neg1 m).2]
    rw [show (-1:Int) + 3^(2*m+1) = 2^1*((-1 + 3^(2*m+1))/2) by omega]
    exact Val_R 1 _ (by omega)

theorem pow3' (k : Nat) : ((-1:G)^k = 1 ∨ (-1:G)^k = -1) ∧ ∃ q : G, (3:G)^k = (-1)^k + p^3*q := by
  induction k with
  | zero => exact ⟨.inl rfl, 0, by grind⟩
  | succ k ih =>
    obtain ⟨h1, q, h2⟩ := ih
    have a : (-1:G)^(k+1) = -(-1)^k := by grind
    refine ⟨by rcases h1 with h|h <;> rw [a, h] <;> decide, 3*q - p*(-1)^k, ?_⟩
    have : (3:G)^(k+1) = 3^k*3 := by grind
    rw [this, h2, a]; have := p4; grind

/-- **(2), first part**: if π³ divides c, u(3^k x + c) = (-1)^k u(x) -/
theorem clock2_a (k : Nat) (x c : G) (hx : ¬ Even x) (hc : ValGe 3 c) :
    ¬ Even (3^k*x + c) ∧ u (3^k*x + c) = (-1)^k*u x := by
  obtain ⟨t, ht⟩ := odd_form x hx
  obtain ⟨s, hs⟩ := hc
  obtain ⟨h1, q, h2⟩ := pow3' k
  have hU := isU_mul h1 (u_isU x)
  have e : 3^k*x + c = (-1)^k*u x + p^3*(q*x + (-1)^k*t + s) := by
    rw [h2, hs]
    have : ((-1:G)^k + p^3*q)*x = (-1)^k*x + p^3*(q*x) := by grind
    rw [this]
    have : (-1:G)^k*x = (-1)^k*u x + p^3*((-1)^k*t) := by
      rw [show (-1:G)^k*u x + p^3*((-1)^k*t) = (-1)^k*(u x + p^3*t) by grind, ← ht]
    rw [this]; grind
  rw [e]; exact ⟨odd_not _ hU, u_spec _ hU⟩
/-- **(2), second part**: if v(c) = 2, u(3^k x + c) = -(-1)^k u(x) -/
theorem clock2_b (k : Nat) (x c : G) (hx : ¬ Even x) (hc : Val 2 c) :
    ¬ Even (3^k*x + c) ∧ u (3^k*x + c) = -((-1)^k*u x) := by
  obtain ⟨s, hs, ho⟩ := hc
  obtain ⟨h1, _⟩ := pow3' k
  have hU := isU_mul h1 (u_isU x)
  obtain ⟨a, b⟩ := clock2_a k x 0 hx ⟨0, by grind⟩
  obtain ⟨t, ht⟩ := odd_form _ a
  rw [b] at ht
  generalize (-1:G)^k*u x = e at *
  obtain ⟨w, hw⟩ := odd_form s ho
  have key : ∃ r, 2*e + p^2*u s = p^3*r := by
    have hs' := u_isU s
    generalize u s = f at *
    have hd : p^3 = ⟨-2,2⟩ := by decide
    rcases hU with h|h|h|h <;> rcases hs' with h'|h'|h'|h' <;> subst h <;> subst h' <;>
      first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨-1, by decide⟩
      | exact ⟨⟨0,1⟩, by decide⟩ | exact ⟨⟨0,-1⟩, by decide⟩
      | exact ⟨⟨1,1⟩, by decide⟩ | exact ⟨⟨-1,-1⟩, by decide⟩
      | exact ⟨⟨1,-1⟩, by decide⟩ | exact ⟨⟨-1,1⟩, by decide⟩
  obtain ⟨r, hr⟩ := key
  have e1 : 3^k*x + c = -e + p^3*(t + r + p^2*w) := by
    have : 3^k*x + c = (3^k*x + 0) + c := by grind
    rw [this, ht, hs]
    have : p^2*s = p^2*u s + p^3*(p^2*w) := by
      rw [show p^2*u s + p^3*(p^2*w) = p^2*(u s + p^3*w) by grind, ← hw]
    rw [this, show p^2*u s = p^3*r - 2*e by rw [← hr]; grind]
    exact (by intros; grind : ∀ e t r w : G, e + p^3*t + (p^3*r - 2*e + p^3*(p^2*w)) = -e + p^3*(t + r + p^2*w)) e t r w
  rw [e1]; exact ⟨odd_not _ (isU_neg hU), u_spec _ (isU_neg hU)⟩

/-- core of (3) and (4): s, g odd. Of the four units u₀, -u₀, i·u₀, -i·u₀ the first gives v(3s+gu) ≥ 3,
    the second gives 2, the other two give 1. -/
theorem four_units (s g : G) (hs : ¬ Even s) (hg : ¬ Even g) :
    ∃ u0, IsU u0 ∧ ValGe 3 (3*s + g*u0) ∧ Val 2 (3*s + g*(-u0)) ∧
      Val 1 (3*s + g*(⟨0,1⟩*u0)) ∧ Val 1 (3*s + g*(-(⟨0,1⟩*u0))) := by
  obtain ⟨a, ha⟩ := odd_form (3*s) (odd_mul odd_3 hs)
  obtain ⟨b, hb⟩ := odd_form g hg
  have he := u_isU (3*s); have hf := u_isU g
  generalize u (3*s) = e at *; generalize u g = f at *
  obtain ⟨u0, h0, h1⟩ : ∃ u0, IsU u0 ∧ f*u0 = -e := by
    rcases he with h|h|h|h <;> rcases hf with h'|h'|h'|h' <;> subst h <;> subst h' <;>
      first
      | exact ⟨1, by decide, by decide⟩ | exact ⟨-1, by decide, by decide⟩
      | exact ⟨⟨0,1⟩, by decide, by decide⟩ | exact ⟨⟨0,-1⟩, by decide, by decide⟩
  have gen : ∀ w : G, 3*s + g*(w*u0) = e*(1-w) + p^3*(a + b*(w*u0)) := by
    intro w
    have : g*(w*u0) = w*(f*u0) + p^3*(b*(w*u0)) := by rw [hb]; grind
    rw [this, h1, ha]; grind
  have hI : p^2*(⟨0,-1⟩:G) = 1 - (-1) := by decide
  have hJ : p*(⟨0,-1⟩:G) = 1 - ⟨0,1⟩ := by decide
  have hK : p*(1:G) = 1 - (-⟨0,1⟩) := by decide
  refine ⟨u0, h0, ⟨a + b*u0, ?_⟩, ⟨e*⟨0,-1⟩ + p*(a + b*(-1*u0)), ?_, ?_⟩,
    ⟨e*⟨0,-1⟩ + p*(p*(a + b*(⟨0,1⟩*u0))), ?_, ?_⟩, ⟨e*1 + p*(p*(a + b*(-⟨0,1⟩*u0))), ?_, ?_⟩⟩
  · have := gen 1
    rw [show g*u0 = g*(1*u0) by grind, this]; grind
  · rw [show g*(-u0) = g*(-1*u0) by grind, gen, ← hI]; generalize (⟨0,-1⟩:G) = w; grind
  · exact odd_add (odd_mul (odd_U he) (by decide)) _
  · rw [gen, ← hJ]; generalize (⟨0,-1⟩:G) = w; grind
  · exact odd_add (odd_mul (odd_U he) (by decide)) _
  · rw [show g*(-((⟨0,1⟩:G)*u0)) = g*(-⟨0,1⟩*u0) by generalize (⟨0,1⟩:G) = w; grind, gen, ← hK]; grind
  · exact odd_add (odd_mul (odd_U he) (by decide)) _

/-- c' = (3c + g u)/π³ exists and is unique when π³ divides the numerator: `ClockStep c g u c'` -/
def ClockStep (c g w c' : G) : Prop := p^3*c' = 3*c + g*w
theorem ClockStep.unique {c g w a b : G} (h : ClockStep c g w a) (h' : ClockStep c g w b) : a = b := by
  have h : p*(p*(p*a)) = p*(p*(p*b)) := by unfold ClockStep at *; grind
  exact p_cancel (p_cancel (p_cancel h))

/-- **(3), v(c) < a**: v(c') = v(c) - 3 -/
theorem clock3_lt (a n : Nat) (g c w : G) (hg : Val a g) (hc : Val n c) (hn : 3 ≤ n) (h : n < a) :
    ∃ c', ClockStep c g w c' ∧ Val (n-3) c' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, a = m+3+1+r := ⟨a-(m+4), by omega⟩
  obtain ⟨s, hs, ho⟩ := hc; obtain ⟨t, ht, _⟩ := hg
  refine ⟨p^m*(3*s + p*(p^r*t*w)), ?_, _, rfl, odd_add (odd_mul odd_3 ho) _⟩
  unfold ClockStep; rw [hs, ht]; grind
/-- **(3), v(c) > a or c = 0**: v(c') = a - 3 -/
theorem clock3_gt (a : Nat) (g c w : G) (hg : Val a g) (ha : 3 ≤ a) (hw : IsU w)
    (hc : ValGe (a+1) c) : ∃ c', ClockStep c g w c' ∧ Val (a-3) c' := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m+3 := ⟨a-3, by omega⟩
  obtain ⟨s, hs⟩ := hc; obtain ⟨t, ht, ho⟩ := hg
  refine ⟨p^m*(t*w + p*(3*s)), ?_, _, rfl, odd_add (odd_mul ho (odd_U hw)) _⟩
  unfold ClockStep; rw [hs, ht]; grind
theorem gate {m n : Nat} {c g w s t : G} (hs : c = p^m*s) (ht : g = p^m*t) (N : Nat) (hN : m + n = N + 3) :
    (Val n (3*s + t*w) → ∃ c', ClockStep c g w c' ∧ Val N c') ∧
    (ValGe n (3*s + t*w) → ∃ c', ClockStep c g w c' ∧ ValGe N c') := by
  have key : ∀ r, 3*s + t*w = p^n*r → ClockStep c g w (p^N*r) := by
    intro r hr
    unfold ClockStep
    have h1 : 3*c + g*w = p^m*(3*s + t*w) := by rw [hs, ht]; grind
    have h2 : p^m*p^n = p^3*p^N := by
      have : p^(m+n) = p^(N+3) := by rw [hN]
      grind
    rw [h1, hr, show p^m*(p^n*r) = (p^m*p^n)*r by grind, h2]; grind
  exact ⟨fun ⟨r, h, o⟩ => ⟨_, key r h, r, rfl, o⟩, fun ⟨r, h⟩ => ⟨_, key r h, r, rfl⟩⟩
/-- **(3), v(c) = a**: two units give v(c') = a-2, one gives a-1, one gives at least a -/
theorem clock3_eq (a : Nat) (g c : G) (hg : Val a g) (ha : 3 ≤ a) (hc : Val a c) :
    ∃ u0, IsU u0 ∧
      (∃ c', ClockStep c g u0 c' ∧ ValGe a c') ∧ (∃ c', ClockStep c g (-u0) c' ∧ Val (a-1) c') ∧
      (∃ c', ClockStep c g (⟨0,1⟩*u0) c' ∧ Val (a-2) c') ∧
      (∃ c', ClockStep c g (-(⟨0,1⟩*u0)) c' ∧ Val (a-2) c') := by
  obtain ⟨s, hs, ho⟩ := hc; obtain ⟨t, ht, ho'⟩ := hg
  obtain ⟨u0, h0, h1, h2, h3, h4⟩ := four_units s t ho ho'
  exact ⟨u0, h0, (gate hs ht a (by omega)).2 h1, (gate hs ht (a-1) (by omega)).1 h2,
    (gate hs ht (a-2) (by omega)).1 h3, (gate hs ht (a-2) (by omega)).1 h4⟩
/-- **(4)** v(c) = 2, h = (-1)^k + 3^k, k ≥ 0, c' = (3c - h u)/π³: two units give v(c') = 0, one 1,
    one at least 2 -/
theorem clock4 (k : Nat) (c : G) (hc : Val 2 c) :
    ∃ u0, IsU u0 ∧
      (∃ c', p^3*c' = 3*c - ((-1)^k + 3^k)*u0 ∧ ValGe 2 c') ∧
      (∃ c', p^3*c' = 3*c - ((-1)^k + 3^k)*(-u0) ∧ Val 1 c') ∧
      (∃ c', p^3*c' = 3*c - ((-1)^k + 3^k)*(⟨0,1⟩*u0) ∧ Val 0 c') ∧
      (∃ c', p^3*c' = 3*c - ((-1)^k + 3^k)*(-(⟨0,1⟩*u0)) ∧ Val 0 c') := by
  obtain ⟨t, ht, ho'⟩ := clock1_h k
  generalize (-1:G)^k + 3^k = h at *
  obtain ⟨s, hs, ho⟩ := hc
  have hn : -h = p^2*(-t) := by rw [ht]; grind
  have ho2 : ¬ Even (-t) := by unfold Even at *; simp; omega
  obtain ⟨u0, h0, h1, h2, h3, h4⟩ := four_units s (-t) ho ho2
  have conv : ∀ w c', ClockStep c (-h) w c' → p^3*c' = 3*c - h*w := by
    intro w c' H; unfold ClockStep at H; rw [H]; grind
  refine ⟨u0, h0, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c', a, b⟩ := (gate hs hn 2 (by omega)).2 h1; exact ⟨c', conv _ _ a, b⟩
  · obtain ⟨c', a, b⟩ := (gate hs hn 1 (by omega)).1 h2; exact ⟨c', conv _ _ a, b⟩
  · obtain ⟨c', a, b⟩ := (gate hs hn 0 (by omega)).1 h3; exact ⟨c', conv _ _ a, b⟩
  · obtain ⟨c', a, b⟩ := (gate hs hn 0 (by omega)).1 h4; exact ⟨c', conv _ _ a, b⟩
/-- the four units listed are all four of them, distinct -/
theorem unit_four (e u0 : G) (h : IsU u0) (he : IsU e) :
    e = u0 ∨ e = -u0 ∨ e = ⟨0,1⟩*u0 ∨ e = -(⟨0,1⟩*u0) := by
  rcases h with h|h|h|h <;> rcases he with h'|h'|h'|h' <;> subst h <;> subst h' <;> decide
/-- three forced steps from an odd point: 3x + u(x) is divisible by π³ -/
theorem three_steps (x : G) (hx : ¬ Even x) : ∃ x', p^3*x' = 3*x + u x := by
  obtain ⟨t, ht⟩ := odd_form x hx
  refine ⟨3*t - p*u x, ?_⟩
  have h : 3*x = 3*(u x + p^3*t) := by rw [← ht]
  rw [h]; generalize u x = e; have := p4; grind
theorem bridge_alg {q x y c e f x' y' g : G} (hy : y = q*x + c) (h1 : p^3*x' = 3*x + e)
    (h2 : p^3*y' = 3*y + f) (hg : f - q*e = g*e) : p^3*(y' - q*x') = 3*c + g*e := by
  have : p^3*(y' - q*x') = p^3*y' - q*(p^3*x') := by grind
  rw [this, h1, h2, hy, ← hg]; grind
/-- **bridge for (3)**: x and y = 3^k x + c odd, π³ ∣ c. After 3 divisions each, the new gap
    y' - 3^k x' is exactly the c' of `ClockStep` with g = (-1)^k - 3^k and unit u(x) -/
theorem bridge3 (k : Nat) (x c : G) (hx : ¬ Even x) (hc : ValGe 3 c) :
    ∃ x' y', p^3*x' = 3*x + u x ∧ p^3*y' = 3*(3^k*x + c) + u (3^k*x + c) ∧
      ClockStep c ((-1)^k - 3^k) (u x) (y' - 3^k*x') := by
  obtain ⟨ho, hu⟩ := clock2_a k x c hx hc
  obtain ⟨x', h1⟩ := three_steps x hx; obtain ⟨y', h2⟩ := three_steps _ ho
  exact ⟨x', y', h1, h2, bridge_alg rfl h1 h2 (by rw [hu]; grind)⟩
/-- **bridge for (4)**: the same with v(c) = 2 and h = (-1)^k + 3^k -/
theorem bridge4 (k : Nat) (x c : G) (hx : ¬ Even x) (hc : Val 2 c) :
    ∃ x' y', p^3*x' = 3*x + u x ∧ p^3*y' = 3*(3^k*x + c) + u (3^k*x + c) ∧
      p^3*(y' - 3^k*x') = 3*c - ((-1)^k + 3^k)*u x := by
  obtain ⟨ho, hu⟩ := clock2_b k x c hx hc
  obtain ⟨x', h1⟩ := three_steps x hx; obtain ⟨y', h2⟩ := three_steps _ ho
  refine ⟨x', y', h1, h2, ?_⟩
  rw [bridge_alg rfl h1 h2 (g := -((-1)^k + 3^k)) (by rw [hu]; grind)]; grind
end G


/-! ### Abstract part: a binary tree of states -/
namespace Tree
open Classical
variable {S : Type} (f g : S → S) (Fu Go : S → Prop)
/-- proportion of the 2^n descendants not merged yet -/
noncomputable def q : Nat → S → Rat
  | 0, s => if Fu s then 0 else 1
  | n+1, s => (q n (f s) + q n (g s))/2
/-- proportion of the paths of length n that have met neither merging nor good states -/
noncomputable def r : Nat → S → Rat
  | 0, s => if Fu s ∨ Go s then 0 else 1
  | n+1, s => if Fu s ∨ Go s then 0 else (r n (f s) + r n (g s))/2
/-- merging can be reached in n steps -/
def Arr : Nat → S → Prop
  | 0, s => Fu s
  | n+1, s => Arr n (f s) ∨ Arr n (g s)
def h : Nat → Rat
  | 0 => 1
  | n+1 => h n / 2
theorem h_pos (n : Nat) : 0 < h n ∧ h n ≤ 1 := by
  induction n with
  | zero => simp [h]; decide
  | succ n ih => simp only [h]; grind
variable {f g Fu Go}
variable (ass : ∀ s, Fu s → Fu (f s) ∧ Fu (g s))
include ass
theorem q_fu (n : Nat) (s : S) (hs : Fu s) : q f g Fu n s = 0 := by
  induction n generalizing s with
  | zero => simp [q, hs]
  | succ n ih => simp only [q]; rw [ih _ (ass s hs).1, ih _ (ass s hs).2]; grind
omit ass in
theorem q_le (n : Nat) (s : S) : 0 ≤ q f g Fu n s ∧ q f g Fu n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [q]; split <;> grind
  | succ n ih => simp only [q]; have := ih (f s); have := ih (g s); grind
omit ass in
theorem r_le (n : Nat) (s : S) : 0 ≤ r f g Fu Go n s ∧ r f g Fu Go n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [r]; split <;> grind
  | succ n ih => simp only [r]; have := ih (f s); have := ih (g s); split <;> grind
theorem Arr_succ (n : Nat) (s : S) (hs : Arr f g Fu n s) : Arr f g Fu (n+1) s := by
  induction n generalizing s with
  | zero => exact .inl (ass s hs).1
  | succ n ih => exact hs.elim (fun h => .inl (ih _ h)) (fun h => .inr (ih _ h))
theorem Arr_mono {n m : Nat} (hm : n ≤ m) (s : S) (hs : Arr f g Fu n s) : Arr f g Fu m s := by
  induction hm with
  | refl => exact hs
  | step _ ih => exact Arr_succ ass _ s ih

noncomputable def bo (n : Nat) (s : S) (f g : S → S) (Fu : S → Prop) : Rat := if Arr f g Fu n s then h n else 0
omit ass in
theorem bo_le (n : Nat) (s : S) : 0 ≤ bo n s f g Fu ∧ bo n s f g Fu ≤ 1 := by
  unfold bo; have := h_pos n; split <;> grind
omit ass in
theorem bo_succ (n : Nat) (s : S) : bo (n+1) s f g Fu ≤ (bo n (f s) f g Fu + bo n (g s) f g Fu)/2 := by
  have := h_pos n
  unfold bo; simp only [Arr, h]
  by_cases a : Arr f g Fu n (f s) <;> by_cases b : Arr f g Fu n (g s) <;> simp only [a, b, or_true, true_or, or_self, if_true, if_false] <;> grind

omit ass in
/-- a block of m steps: the mean of W does not increase and a part of the paths merges -/
theorem block (W : S → Rat) (hW : ∀ s, 0 ≤ W s) (sup : ∀ s, ¬ Fu s → ¬ Go s → W (f s) + W (g s) ≤ 2*W s)
    (n : Nat) (l : Rat) (hl : 0 ≤ l) (H : ∀ s, r f g Fu Go n s ≤ W s + l) (m : Nat) (s : S) :
    r f g Fu Go (m+n) s ≤ W s + l*(1 - bo m s f g Fu) := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_add]
    by_cases hs : Fu s
    · have : r f g Fu Go n s = 0 := by cases n <;> simp [r, hs]
      have h2 : bo 0 s f g Fu = 1 := by simp [bo, Arr, hs, h]
      have := hW s; rw [h2]; grind
    · have h2 : bo 0 s f g Fu = 0 := by simp [bo, Arr, hs]
      have := H s; rw [h2]; grind
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]; simp only [r]
    have b1 := bo_le (f := f) (g := g) (Fu := Fu) (m+1) s
    have h0 : 0 ≤ l*(1 - bo (m+1) s f g Fu) := Rat.mul_nonneg hl (by grind)
    split
    · have := hW s; grind
    · rename_i hs
      have h1 := ih (f s); have h2 := ih (g s)
      have h3 := sup s (fun h => hs (.inl h)) (fun h => hs (.inr h))
      have h4 := Rat.mul_le_mul_of_nonneg_left (bo_succ (f := f) (g := g) (Fu := Fu) m s) hl
      generalize bo m (f s) f g Fu = x at *
      generalize bo m (g s) f g Fu = y at *
      generalize bo (m+1) s f g Fu = z at *
      grind

def pw (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => x * pw x n
omit ass in
theorem pw_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ pw x n := by
  induction n with
  | zero => simp [pw]; decide
  | succ n ih => exact Rat.mul_nonneg hx ih
omit ass in
theorem pw_bern {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : Nat) : pw (1-x) n * (1 + (n:Rat)*x) ≤ 1 := by
  induction n with
  | zero => simp only [pw]; grind
  | succ n ih =>
    have hp := pw_nonneg (x := 1-x) (by grind) n
    have hn : (0:Rat) ≤ (n:Rat) := by exact_mod_cast Nat.zero_le n
    have e : ((n+1:Nat):Rat) = (n:Rat)+1 := by grind
    simp only [pw]; rw [e]
    have h3 : 0 ≤ pw (1-x) n * (((n:Rat)+1)*(x*x)) := Rat.mul_nonneg hp (Rat.mul_nonneg (by grind) (Rat.mul_nonneg h0 h0))
    grind
omit ass in
theorem arch (x : Rat) : ∃ n : Nat, x ≤ (n:Rat) := by
  refine ⟨x.ceil.toNat, ?_⟩
  have h1 : x ≤ (x.ceil : Rat) := Rat.le_ceil
  have h2 : ((x.ceil:Int):Rat) ≤ ((x.ceil.toNat:Int):Rat) := by
    exact_mod_cast Int.self_le_toNat _
  exact Rat.le_trans h1 (by exact_mod_cast h2)
omit ass in
theorem pw_small {x e : Rat} (h0 : 0 < x) (h1 : x ≤ 1) (he : 0 < e) : ∃ n, pw (1-x) n ≤ e := by
  obtain ⟨n, hn⟩ := arch (1/(x*e))
  refine ⟨n, ?_⟩
  have hb := pw_bern (Rat.le_of_lt h0) h1 n
  have hp := pw_nonneg (x := 1-x) (by grind) n
  have hxe : 0 < x*e := Rat.mul_pos h0 he
  have h3 : 1 ≤ (n:Rat)*(x*e) := by
    have := Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt hxe)
    have h4 : 1/(x*e)*(x*e) = 1 := by rw [Rat.div_mul_cancel (by grind)]
    grind
  -- pw * n x ≤ 1 ≤ n x e
  false_or_by_contra
  rename_i hc
  have hc : e < pw (1-x) n := by grind
  have hnx : 0 ≤ (n:Rat)*x := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le n) (Rat.le_of_lt h0)
  have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hc) hnx
  have hp2 : 0 < pw (1-x) n := by grind
  grind

omit ass in
/-- from every state, sooner or later one meets merging or a good state, except for a small proportion -/
theorem return_bound (W : S → Rat) (hW : ∀ s, 0 ≤ W s) (sup : ∀ s, ¬ Fu s → ¬ Go s → W (f s) + W (g s) ≤ 2*W s)
    (rag : ∀ L : Rat, ∃ K, ∀ s, W s ≤ L → Arr f g Fu K s) (s : S) (e : Rat) (he : 0 < e) :
    ∃ n, r f g Fu Go n s ≤ e := by
  -- L large: W s / L ≤ e/2
  have hL : ∃ L : Rat, 0 < L ∧ W s * (1/L) ≤ e/2 := by
    refine ⟨2*(W s + 1)/e, ?_, ?_⟩
    · have := hW s; rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 he)
    · have h1 := hW s
      have h2 : 1/(2*(W s + 1)/e) = e/(2*(W s+1)) := by grind
      rw [h2]
      have h3 : W s * (e/(2*(W s+1))) = (e/2)*(W s * (1/(W s+1))) := by grind
      rw [h3]
      have h4 : W s * (1/(W s+1)) ≤ 1 := by
        have : (W s+1)*(1/(W s+1)) = 1 := by grind
        have h5 : 0 < 1/(W s+1) := by rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 (by grind))
        grind
      have := Rat.mul_le_mul_of_nonneg_left h4 (show 0 ≤ e/2 by grind)
      grind
  obtain ⟨L, hL, hs⟩ := hL
  obtain ⟨K, hK⟩ := rag L
  have hi : 0 < 1/L := by rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 hL)
  have hLi : L*(1/L) = 1 := by grind
  generalize 1/L = i at *
  have hh := h_pos K
  have main : ∀ j, ∀ s, r f g Fu Go (j*K) s ≤ W s * i + pw (1 - h K) j := by
    intro j
    induction j with
    | zero =>
      intro s; have := (r_le (f := f) (g := g) (Fu := Fu) (Go := Go) (0*K) s).2
      have := Rat.mul_nonneg (hW s) (Rat.le_of_lt hi)
      simp only [pw]; grind
    | succ j ih =>
      intro s
      have hp := pw_nonneg (x := 1 - h K) (by grind) j
      have hp' := pw_nonneg (x := 1 - h K) (by grind) (j+1)
      by_cases c : W s ≤ L
      · have := block (f := f) (g := g) (Fu := Fu) (Go := Go) (fun s => W s * i)
          (fun s => Rat.mul_nonneg (hW s) (Rat.le_of_lt hi))
          (fun s h1 h2 => by have := Rat.mul_le_mul_of_nonneg_right (sup s h1 h2) (Rat.le_of_lt hi); grind)
          (j*K) _ hp ih K s
        rw [show (j+1)*K = K + j*K by rw [Nat.succ_mul]; omega]
        have hb : bo K s f g Fu = h K := by simp [bo, hK s c]
        rw [hb] at this; simp only [pw]; grind
      · have h1 := (r_le (f := f) (g := g) (Fu := Fu) (Go := Go) ((j+1)*K) s).2
        have := Rat.mul_le_mul_of_nonneg_right (show L ≤ W s by grind) (Rat.le_of_lt hi)
        grind
  obtain ⟨j, hj⟩ := pw_small hh.1 hh.2 (show 0 < e/2 by grind)
  exact ⟨j*K, by have := main j s; grind⟩

/-- from a state that can merge in m steps -/
theorem one_step (d : Rat) (hd0 : 0 ≤ d) (H : ∀ s, ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d) (m : Nat) (s : S) :
    ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d*(1 - bo m s f g Fu) := by
  induction m generalizing s with
  | zero =>
    by_cases hs : Fu s
    · refine ⟨0, fun n _ => ?_⟩; rw [q_fu ass n s hs]
      exact Rat.mul_nonneg hd0 (by have := bo_le (f := f) (g := g) (Fu := Fu) 0 s; grind)
    · obtain ⟨N, hN⟩ := H s
      have h2 : bo 0 s f g Fu = 0 := by simp [bo, Arr, hs]
      exact ⟨N, fun n hn => by rw [h2]; have := hN n hn; grind⟩
  | succ m ih =>
    obtain ⟨N1, h1⟩ := ih (f s); obtain ⟨N2, h2⟩ := ih (g s)
    refine ⟨N1+N2+1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    have h1 := h1 n (by omega); have h2 := h2 n (by omega)
    have h4 := Rat.mul_le_mul_of_nonneg_left (bo_succ (f := f) (g := g) (Fu := Fu) m s) hd0
    simp only [q]; grind

theorem two_step (d : Rat) (hd0 : 0 ≤ d) (H : ∀ s, ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d) (K : Nat)
    (hG : ∀ s, Go s → Arr f g Fu K s) (m : Nat) (s : S) :
    ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d*(1 - h K) + r f g Fu Go m s := by
  have hh := h_pos K
  have h0 : 0 ≤ d*(1 - h K) := Rat.mul_nonneg hd0 (by grind)
  have hF : ∀ m s, Fu s ∨ Go s → ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ d*(1 - h K) + r f g Fu Go m s := by
    intro m s hs
    have hr := (r_le (f := f) (g := g) (Fu := Fu) (Go := Go) m s).1
    rcases hs with hs | hs
    · exact ⟨0, fun n _ => by rw [q_fu ass n s hs]; grind⟩
    · obtain ⟨N, hN⟩ := one_step ass d hd0 H K s
      have hb : bo K s f g Fu = h K := by simp [bo, hG s hs]
      rw [hb] at hN
      exact ⟨N, fun n hn => by have := hN n hn; grind⟩
  induction m generalizing s with
  | zero =>
    by_cases hs : Fu s ∨ Go s
    · exact hF 0 s hs
    · refine ⟨0, fun n _ => ?_⟩
      have := (q_le (f := f) (g := g) (Fu := Fu) n s).2
      simp only [r, hs, if_false]; grind
  | succ m ih =>
    by_cases hs : Fu s ∨ Go s
    · exact hF _ s hs
    · obtain ⟨N1, h1⟩ := ih (f s); obtain ⟨N2, h2⟩ := ih (g s)
      refine ⟨N1+N2+1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
      have h1 := h1 n (by omega); have h2 := h2 n (by omega)
      simp only [q, r, hs, if_false]; grind

/-- **Abstract lemma.** W ≥ 0 does not increase on average outside the good states; where W is bounded,
    merging can be reached in a bounded number of steps; in the good states W is bounded.
    Then from every state the unmerged proportion tends to 0. -/
theorem merging_certain (W : S → Rat) (hW : ∀ s, 0 ≤ W s)
    (sup : ∀ s, ¬ Fu s → ¬ Go s → W (f s) + W (g s) ≤ 2*W s)
    (rag : ∀ L : Rat, ∃ K, ∀ s, W s ≤ L → Arr f g Fu K s) (L0 : Rat) (hG : ∀ s, Go s → W s ≤ L0)
    (s : S) (e : Rat) (he : 0 < e) : ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ e := by
  obtain ⟨K, hK⟩ := rag L0
  have hh := h_pos K
  have main : ∀ j, ∀ s, ∃ N, ∀ n, N ≤ n → q f g Fu n s ≤ pw (1 - h K) j + e/2 := by
    intro j
    induction j with
    | zero => intro s; exact ⟨0, fun n _ => by have := (q_le (f := f) (g := g) (Fu := Fu) n s).2; simp only [pw]; grind⟩
    | succ j ih =>
      intro s
      have hp := pw_nonneg (x := 1 - h K) (by grind) j
      obtain ⟨m, hm⟩ := return_bound W hW sup rag s (h K * (e/2)) (Rat.mul_pos hh.1 (by grind))
      obtain ⟨N, hN⟩ := two_step ass (pw (1 - h K) j + e/2) (by grind) ih K (fun s hs => hK s (hG s hs)) m s
      exact ⟨N, fun n hn => by have := hN n hn; simp only [pw]; grind⟩
  obtain ⟨j, hj⟩ := pw_small hh.1 hh.2 (show 0 < e/2 by grind)
  obtain ⟨N, hN⟩ := main j s
  exact ⟨N, fun n hn => by have := hN n hn; grind⟩
end Tree

namespace G
/-! ### Orbits digit by digit -/
/-- constant: 1/√2 < κ = 0.7072 -/
def κ : Rat := 7072/10000
/-- state of an orbit: value v at the last free time, pending divisions r, multiplications m, series P -/
structure Orb where
  v : G
  r : Nat
  m : Nat
  P : Rat
def half3 (v : G) : G := halve (halve (halve (3*v + u v)))
def stp (o : Orb) : Orb :=
  if o.r = 0 then if Even o.v then ⟨halve o.v, 0, o.m, κ*o.P⟩ else ⟨o.v, 2, o.m+1, κ*(3*o.P+1)⟩
  else if o.r = 1 then ⟨half3 o.v, 0, o.m, κ*o.P⟩ else ⟨o.v, 1, o.m, κ*o.P⟩
def orb (a : G) (P0 : Rat) (z : G) : Nat → Orb
  | 0 => ⟨z + a, 0, 0, P0⟩
  | t+1 => stp (orb a P0 z t)

theorem half3_eq {e : G} (t : G) (h : IsU e) : half3 (e + p^3*t) = 3*t - p*e := by
  unfold half3; rw [u_spec t h, show 3*(e+p^3*t)+e = p*(p*(p*(3*t - p*e))) by have := p4; grind, dim_p, dim_p, dim_p]
theorem half3_spec {v : G} (h : ¬ Even v) : p^3*half3 v = 3*v + u v := by
  obtain ⟨t, ht⟩ := odd_form v h
  have hu := u_isU v
  generalize u v = e at *; subst ht
  rw [half3_eq t hu]; have := p4; grind
theorem u_shift {v : G} (h : ¬ Even v) (s : G) : u (v + p^3*s) = u v ∧ ¬ Even (v + p^3*s) := by
  obtain ⟨t, ht⟩ := odd_form v h
  have hu := u_isU v
  have e : v + p^3*s = u v + p^3*(t+s) := by rw [show u v + p^3*(t+s) = (u v + p^3*t) + p^3*s by grind, ← ht]
  rw [e]; exact ⟨u_spec _ hu, odd_not _ hu⟩
theorem half3_shift {v : G} (h : ¬ Even v) (s : G) : half3 (v + p^3*s) = half3 v + 3*s := by
  have h1 := half3_spec h; have h2 := half3_spec (u_shift h s).2
  rw [(u_shift h s).1] at h2
  have : p*(p*(p*half3 (v + p^3*s))) = p*(p*(p*(half3 v + 3*s))) := by grind
  exact p_cancel (p_cancel (p_cancel this))
theorem dim_shift {v : G} (h : Even v) (s : G) : halve (v + p*s) = halve v + s ∧ Even (v + p*s) := by
  obtain ⟨t, rfl⟩ := (even_iff v).1 h
  rw [show p*t + p*s = p*(t+s) by grind, dim_p, dim_p]; exact ⟨rfl, even_yes _⟩
theorem odd_shift {v : G} (h : ¬ Even v) (s : G) : ¬ Even (v + p*s) := by
  unfold Even at *; simp; omega

/-- after t digits, changing the later digits does not change r, m, P and shifts v in a known way (Theorem 4) -/
def Shift (o o' : Orb) (s : G) : Prop := o'.r = o.r ∧ o'.m = o.m ∧ o'.P = o.P ∧
  ((o.r = 0 ∧ o'.v = o.v + 3^o.m*s) ∨
   (o.r = 1 ∧ ¬ Even o.v ∧ ∃ m, o.m = m+1 ∧ o'.v = o.v + p^2*(3^m*s)) ∨
   (o.r = 2 ∧ ¬ Even o.v ∧ ∃ m, o.m = m+1 ∧ o'.v = o.v + p*(3^m*s)))
theorem Shift.stp {o o' : Orb} {s : G} (h : Shift o o' (p*s)) : Shift (stp o) (stp o') s := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4; subst h1 h2 h3
  rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, ho, n, rfl, rfl⟩ | ⟨rfl, ho, n, rfl, rfl⟩
  · rw [show (3:G)^m'*(p*s) = p*(3^m'*s) by grind]
    by_cases hv : Even v
    · have := dim_shift hv (3^m'*s)
      simp only [G.stp, hv, this.2, if_true, this.1]
      exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · have := odd_shift hv (3^m'*s)
      simp only [G.stp, hv, this, if_true, if_false]
      exact ⟨rfl, rfl, rfl, .inr (.inr ⟨rfl, hv, m', rfl, rfl⟩)⟩
  · have := half3_shift ho (3^n*s)
    rw [show p^2*((3:G)^n*(p*s)) = p^3*(3^n*s) by grind]
    simp only [G.stp, this]
    exact ⟨rfl, rfl, rfl, .inl ⟨rfl, by simp; grind⟩⟩
  · refine ⟨rfl, rfl, rfl, .inr (.inl ⟨rfl, ho, n, rfl, ?_⟩)⟩
    simp [G.stp]; grind
theorem orb_shift (a : G) (P0 : Rat) (z : G) (t : Nat) (s : G) :
    Shift (orb a P0 z t) (orb a P0 (z + p^t*s) t) s := by
  induction t generalizing s with
  | zero => exact ⟨rfl, rfl, rfl, .inl ⟨rfl, by simp [orb]; grind⟩⟩
  | succ t ih => 
    have := (ih (p*s)).stp
    rw [show z + p^t*(p*s) = z + p^(t+1)*s by grind] at this
    exact this

/-- form of a state: r ≤ 2, and v odd if there are pending divisions -/
theorem orb_r (a : G) (P0 : Rat) (z : G) (t : Nat) :
    (orb a P0 z t).r = 0 ∨ ((orb a P0 z t).r = 1 ∧ ¬ Even (orb a P0 z t).v) ∨
     ((orb a P0 z t).r = 2 ∧ ¬ Even (orb a P0 z t).v) := by
  rcases (orb_shift a P0 z t 0).2.2.2 with h | h | h
  · exact .inl h.1
  · exact .inr (.inl ⟨h.1, h.2.1⟩)
  · exact .inr (.inr ⟨h.1, h.2.1⟩)

/-! link with the true iterates of V, and size (Theorem 9) -/
theorem V3 {v : G} (h : ¬ Even v) : Vn 3 v = half3 v ∧ od 3 v = 1 := by
  obtain ⟨t, ht⟩ := odd_form v h
  have hu := u_isU v
  generalize u v = e at *; subst ht
  rw [half3_eq t hu]
  have h1 := V_odd t hu
  have h2 : p^2*(3*t-p*e) = p*(p*(3*t-p*e)) := by grind
  constructor
  · simp only [Vn]; rw [h1, h2, V_even, V_even]
  · simp only [od, h, if_false]; rw [h1, h2, V_even, if_pos (even_yes _), if_pos (even_yes _)]
/-- at every time: number of steps t', true value and multiplications -/
theorem orb_V (a : G) (P0 : Rat) (z : G) (t : Nat) : ∃ t' m',
    Vn t' (z+a) = (orb a P0 z t).v ∧ od t' (z+a) = m' ∧
    (((orb a P0 z t).r = 0 ∧ t' = t ∧ m' = (orb a P0 z t).m) ∨
     ((orb a P0 z t).r = 1 ∧ t = t'+2 ∧ (orb a P0 z t).m = m'+1 ∧ ¬ Even (orb a P0 z t).v) ∨
     ((orb a P0 z t).r = 2 ∧ t = t'+1 ∧ (orb a P0 z t).m = m'+1 ∧ ¬ Even (orb a P0 z t).v)) := by
  induction t with
  | zero => exact ⟨0, 0, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | succ t ih =>
    obtain ⟨t', m', h1, h2, h3⟩ := ih
    simp only [orb]
    generalize orb a P0 z t = o at *
    obtain ⟨v, r, m, P⟩ := o
    simp only at h1 h2 h3
    rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, ho⟩ | ⟨rfl, rfl, rfl, ho⟩
    · by_cases hv : Even v
      · refine ⟨t'+1, _, ?_, rfl, .inl ?_⟩
        · rw [Vn_add, h1]; simp [Vn, V, stp, hv]
        · rw [od_add, h1, h2]; simp [od, stp, hv]
      · exact ⟨t', _, by simp [stp, hv, h1], rfl, .inr (.inr (by simp [stp, hv, h2]))⟩
    · refine ⟨t'+3, _, ?_, rfl, .inl ?_⟩
      · rw [Vn_add, h1, (V3 ho).1]; simp [stp]
      · rw [od_add, h1, h2, (V3 ho).2]; simp [stp]
    · exact ⟨t', _, by simp [stp, h1], rfl, .inr (.inl (by simp [stp, h2, ho]))⟩

/-- |z| ≤ r, with r rational -/
def Le (z : G) (r : Rat) : Prop := 0 ≤ r ∧ ((nsq z : Int) : Rat) ≤ r*r
theorem sq_nn (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind
theorem sq_le {x y : Rat} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  false_or_by_contra
  have h1 : 0 < x - y := by grind
  have h2 : 0 < x + y := by grind
  have := Rat.mul_pos h1 h2; grind
theorem Le.add {a b : G} {r s : Rat} (h1 : Le a r) (h2 : Le b s) : Le (a+b) (r+s) := by
  obtain ⟨hr, h1⟩ := h1; obtain ⟨hs, h2⟩ := h2
  refine ⟨by grind, ?_⟩
  have e1 : ((nsq a:Int):Rat) = (a.re:Rat)*a.re + (a.im:Rat)*a.im := by simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  have e2 : ((nsq b:Int):Rat) = (b.re:Rat)*b.re + (b.im:Rat)*b.im := by simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  have e3 : ((nsq (a+b):Int):Rat) = ((a.re:Rat)+b.re)*((a.re:Rat)+b.re) + ((a.im:Rat)+b.im)*((a.im:Rat)+b.im) := by
    simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  rw [e3]; rw [e1] at h1; rw [e2] at h2
  generalize (a.re:Rat) = x at *; generalize (a.im:Rat) = y at *
  generalize (b.re:Rat) = z at *; generalize (b.im:Rat) = w at *
  have key : x*z + y*w ≤ r*s := by
    apply sq_le (Rat.mul_nonneg hr hs)
    have h3 := sq_nn (x*w - y*z)
    have h4 := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ z*z+w*w by have := sq_nn z; have := sq_nn w; grind)
    have h5 := Rat.mul_le_mul_of_nonneg_left h2 (sq_nn r)
    grind
  grind
theorem nsqR_mul (a b : G) : ((nsq (a*b):Int):Rat) = (nsq a:Int)*(nsq b:Int) := by rw [nsq_mul, Rat.intCast_mul]
theorem Le.mono {a : G} {r s : Rat} (h : Le a r) (hs : r ≤ s) : Le a s :=
  ⟨by have := h.1; grind, by
    have h1 := Rat.mul_le_mul_of_nonneg_left hs h.1
    have h2 := Rat.mul_le_mul_of_nonneg_right hs (show 0 ≤ s by have := h.1; grind)
    have := h.2; grind⟩
end G

namespace G
/-! ### The waiting time (clock) as a decreasing function -/
/-- min(v(c), a) -/
def vt : Nat → G → Nat
  | 0, _ => 0
  | n+1, c => if Even c then 1 + vt n (halve c) else 0
theorem vt_ge (a : Nat) (c : G) (h : ValGe a c) : vt a c = a := by
  induction a generalizing c with
  | zero => rfl
  | succ a ih =>
    obtain ⟨s, rfl⟩ := h
    rw [show p^(a+1)*s = p*(p^a*s) by grind]
    simp only [vt, even_yes, if_true, dim_p]; rw [ih _ ⟨s, rfl⟩]; omega
theorem vt_lt (a n : Nat) (c : G) (hn : n < a) (h : Val n c) : vt a c = n := by
  induction a generalizing c n with
  | zero => omega
  | succ a ih =>
    obtain ⟨s, rfl, hs⟩ := h
    cases n with
    | zero => rw [show p^0*s = s by grind]; simp [vt, hs]
    | succ n =>
      rw [show p^(n+1)*s = p*(p^n*s) by grind]
      simp only [vt, even_yes, if_true, dim_p]; rw [ih n _ (by omega) ⟨s, rfl, hs⟩]; omega
theorem vt_le (a : Nat) (c : G) : vt a c ≤ a := by
  induction a generalizing c with
  | zero => simp [vt]
  | succ a ih => simp only [vt]; have := ih (halve c); split <;> omega
theorem val_cases (a : Nat) (c : G) : ValGe a c ∨ ∃ n, n < a ∧ Val n c := by
  induction a generalizing c with
  | zero => exact .inl ⟨c, by grind⟩
  | succ a ih =>
    by_cases h : Even c
    · obtain ⟨t, rfl⟩ := (even_iff c).1 h
      rcases ih t with ⟨s, rfl⟩ | ⟨n, hn, s, rfl, hs⟩
      · exact .inl ⟨s, by grind⟩
      · exact .inr ⟨n+1, by omega, s, by grind, hs⟩
    · exact .inr ⟨0, by omega, c, by grind, h⟩
/-- waiting time: bound on the mean duration until the next active time -/
def tau (a : Nat) (c : G) : Nat :=
  if vt a c = 0 then 0 else if vt a c = a then 2*a+4 else vt a c + a + 3
theorem tau_le (a : Nat) (c : G) : tau a c ≤ 2*a+4 := by
  unfold tau; have := vt_le a c; (repeat' split) <;> omega
theorem tau_lt {a n : Nat} {c : G} (h : Val n c) (hn : n < a) : tau a c = if n = 0 then 0 else n+a+3 := by
  unfold tau; rw [vt_lt a n c hn h]; (repeat' split) <;> omega
theorem tau_ge {a : Nat} {c : G} (h : ValGe a c) (ha : 0 < a) : tau a c = 2*a+4 := by
  unfold tau; rw [vt_ge a c h]; (repeat' split) <;> omega

theorem pow3m (m : Nat) : ∃ q : G, (3:G)^m = 1 + p^3*q ∨ (3:G)^m = -1 + p^3*q := by
  obtain ⟨h, q, hq⟩ := pow3' m
  rcases h with h | h <;> rw [h] at hq
  · exact ⟨q, .inl hq⟩
  · exact ⟨q, .inr hq⟩
def d3 (z : G) : G := halve (halve (halve z))
/-- the next two digits choose one of the four units -/
theorem units4 (F : G → Nat) (m : Nat) {v : G} (h : ¬ Even v) :
    F (u v) + F (u (v + 3^m*p)) + F (u (v + 3^m*p^2)) + F (u (v + 3^m*(p+p^2))) =
    F 1 + F (-1) + F ⟨0,1⟩ + F ⟨0,-1⟩ := by
  obtain ⟨t, ht⟩ := odd_form v h
  have hu := u_isU v
  generalize u v = e at *; subst ht
  obtain ⟨q, hq⟩ := pow3m m
  have key : ∀ x : G, ∀ s : G, s = 1 ∨ s = -1 → (3:G)^m = s + p^3*q → ∀ f, IsU f → (e + s*x = f + p^3*d3 (e + s*x - f)) →
      u (e + p^3*t + 3^m*x) = f := by
    intro x s _ h3 f hf hy
    generalize d3 (e + s*x - f) = y at hy
    have : e + p^3*t + 3^m*x = f + p^3*(y + t + q*x) := by
      rw [h3, show f + p^3*(y+t+q*x) = (f + p^3*y) + p^3*(t+q*x) by grind, ← hy]; grind
    rw [this]; exact u_spec _ hf
  rcases hq with hq | hq <;>
  · have k1 := key p _ (by simp) hq
    have k2 := key (p^2) _ (by simp) hq
    have k3 := key (p+p^2) _ (by simp) hq
    clear key hq
    rcases hu with h|h|h|h <;> subst h
    all_goals
      first
      | rw [k1 ⟨0,1⟩ (by decide) (by decide)]
      | rw [k1 ⟨0,-1⟩ (by decide) (by decide)]
      | rw [k1 1 (by decide) (by decide)]
      | rw [k1 (-1) (by decide) (by decide)]
    all_goals
      first
      | rw [k2 ⟨0,1⟩ (by decide) (by decide)]
      | rw [k2 ⟨0,-1⟩ (by decide) (by decide)]
      | rw [k2 1 (by decide) (by decide)]
      | rw [k2 (-1) (by decide) (by decide)]
    all_goals
      first
      | rw [k3 ⟨0,1⟩ (by decide) (by decide)]
      | rw [k3 ⟨0,-1⟩ (by decide) (by decide)]
      | rw [k3 1 (by decide) (by decide)]
      | rw [k3 (-1) (by decide) (by decide)]
    all_goals omega
theorem units4' (F : G → Nat) {e : G} (h : IsU e) :
    F e + F (-e) + F (⟨0,1⟩*e) + F (-(⟨0,1⟩*e)) = F 1 + F (-1) + F ⟨0,1⟩ + F ⟨0,-1⟩ := by
  rcases h with h|h|h|h <;> subst h
  · rw [show (⟨0,1⟩:G)*1 = ⟨0,1⟩ by decide, show -(⟨0,1⟩:G) = ⟨0,-1⟩ by decide]
  · rw [show (⟨0,1⟩:G)*(-1) = ⟨0,-1⟩ by decide, show -(⟨0,-1⟩:G) = ⟨0,1⟩ by decide, show -(-1:G) = 1 by decide]; omega
  · rw [show (⟨0,1⟩:G)*⟨0,1⟩ = -1 by decide, show -(⟨0,1⟩:G) = ⟨0,-1⟩ by decide, show -(-1:G) = 1 by decide]; omega
  · rw [show (⟨0,1⟩:G)*⟨0,-1⟩ = 1 by decide, show -(⟨0,-1⟩:G) = ⟨0,1⟩ by decide]; omega

theorem d3_p {c z : G} (h : p^3*c = z) : d3 z = c := by
  subst h; unfold d3; rw [show p^3*c = p*(p*(p*c)) by grind, dim_p, dim_p, dim_p]

/-- **clock**: on average, one free step while waiting makes tau decrease by its duration -/
theorem clock (a n m : Nat) (x y c : G) (ha : 4 ≤ a) (hg : Val a ((-1:G)^n - 3^n)) (hx : ¬ Even x)
    (hy : y = 3^n*x + c) (hc : Even c) :
    4*tau a (halve c) + (tau a (half3 y - 3^n*half3 x)
      + tau a (half3 (y + 3^n*(3^m*p)) - 3^n*half3 (x + 3^m*p))
      + tau a (half3 (y + 3^n*(3^m*p^2)) - 3^n*half3 (x + 3^m*p^2))
      + tau a (half3 (y + 3^n*(3^m*(p+p^2))) - 3^n*half3 (x + 3^m*(p+p^2)))) + 16 ≤ 8*tau a c := by
  -- the new c as a function of the unit
  have odd1 : ∀ w : G, ¬ Even (x + 3^m*(p*w)) := fun w => by
    rw [show x + 3^m*(p*w) = x + p*(3^m*w) by grind]; exact odd_shift hx _
  have sh : ∀ w : G, y + 3^n*(3^m*(p*w)) = 3^n*(x + 3^m*(p*w)) + c := fun w => by rw [hy]; grind
  have sum_units : ∀ F : G → Nat, (∀ x', ¬ Even x' → tau a (half3 (3^n*x' + c) - 3^n*half3 x') = F (u x')) →
      (tau a (half3 y - 3^n*half3 x)
      + tau a (half3 (y + 3^n*(3^m*p)) - 3^n*half3 (x + 3^m*p))
      + tau a (half3 (y + 3^n*(3^m*p^2)) - 3^n*half3 (x + 3^m*p^2))
      + tau a (half3 (y + 3^n*(3^m*(p+p^2))) - 3^n*half3 (x + 3^m*(p+p^2)))) = F 1 + F (-1) + F ⟨0,1⟩ + F ⟨0,-1⟩ := by
    intro F hF
    have e1 : p = p*1 := by decide
    have e2 : p^2 = p*p := by decide
    have e3 : p + p^2 = p*(1+p) := by decide
    have h1 := sh 1; have h2 := sh p; have h3 := sh (1+p)
    have o1 := odd1 1; have o2 := odd1 p; have o3 := odd1 (1+p)
    rw [← e1] at h1 o1; rw [← e2] at h2 o2; rw [← e3] at h3 o3
    rw [h1, h2, h3, hF _ o1, hF _ o2, hF _ o3, hy, hF _ hx]
    exact units4 F m hx
  obtain ⟨c1, rfl⟩ := (even_iff c).1 hc
  rw [dim_p]
  have T := tau_le a
  rcases val_cases a (p*c1) with hv | ⟨w, hw, hv⟩
  · -- v(c) ≥ a
    rw [tau_ge hv (by omega)]
    have h3 : ValGe 3 (p*c1) := by
      obtain ⟨s, hs⟩ := hv
      obtain ⟨b, rfl⟩ : ∃ b, a = b+3 := ⟨a-3, by omega⟩
      exact ⟨p^b*s, by rw [hs]; grind⟩
    have hF : ∀ x', ¬ Even x' → tau a (half3 (3^n*x' + p*c1) - 3^n*half3 x') =
        (fun e => tau a (d3 (3*(p*c1) + ((-1)^n - 3^n)*e))) (u x') := by
      intro x' hx'
      obtain ⟨x1, y1, h1, h2, h4⟩ := bridge3 n x' (p*c1) hx' h3
      have hm := half3_spec hx'
      have hm2 := half3_spec (clock2_a n x' _ hx' h3).1
      have : half3 x' = x1 := by have := h1.trans hm.symm; rw [← d3_p h1, d3_p hm]
      have h5 : half3 (3^n*x' + p*c1) = y1 := by rw [← d3_p h2, d3_p hm2]
      simp only; rw [this, h5, d3_p h4]
    rw [sum_units (fun e => tau a (d3 (3*(p*c1) + ((-1)^n - 3^n)*e))) hF]
    rcases val_cases (a+1) (p*c1) with hv1 | ⟨w, hw, hv1⟩
    · have hU : ∀ e, IsU e → tau a (d3 (3*(p*c1) + ((-1)^n - 3^n)*e)) ≤ 2*a := by
        intro e he
        obtain ⟨c', h1, h2⟩ := clock3_gt a _ _ e hg (by omega) he hv1
        rw [d3_p h1, tau_lt h2 (by omega)]; split <;> omega
      have := hU 1 (by decide); have := hU (-1) (by decide); have := hU ⟨0,1⟩ (by decide); have := hU ⟨0,-1⟩ (by decide)
      have := T c1
      omega
    · have hwa : w = a := by
        have := vt_ge a _ hv
        by_cases h : w < a
        · rw [vt_lt a w _ h hv1] at this; exact this
        · omega
      subst hwa
      obtain ⟨u0, hu0, ⟨_, a1, b1⟩, ⟨_, a2, b2⟩, ⟨_, a3, b3⟩, ⟨_, a4, b4⟩⟩ := clock3_eq w _ _ hg (by omega) hv1
      rw [← units4' (fun e => tau w (d3 (3*(p*c1) + ((-1)^n - 3^n)*e))) hu0]
      rw [d3_p a1, d3_p a2, d3_p a3, d3_p a4, tau_lt b2 (by omega), tau_lt b3 (by omega), tau_lt b4 (by omega)]
      have h5 : Val (w-1) c1 := by
        obtain ⟨s, hs, ho⟩ := hv1
        obtain ⟨b, rfl⟩ : ∃ b, w = b+1 := ⟨w-1, by omega⟩
        exact ⟨s, p_cancel (by rw [hs]; simp; grind), ho⟩
      rw [tau_lt h5 (by omega)]
      rename_i c' _ _ _
      have := T c'
      repeat' split
      all_goals omega
  · have hw0 : w ≠ 0 := by
      rintro rfl; obtain ⟨s, hs, ho⟩ := hv
      apply ho; rw [show s = p*c1 by rw [hs]; grind]; exact even_yes _
    have h5 : Val (w-1) c1 := by
      obtain ⟨s, hs, ho⟩ := hv
      obtain ⟨b, rfl⟩ : ∃ b, w = b+1 := ⟨w-1, by omega⟩
      exact ⟨s, p_cancel (by rw [hs]; simp; grind), ho⟩
    rw [tau_lt hv hw, tau_lt h5 (by omega), if_neg hw0]
    by_cases h1 : w = 1
    · subst h1
      have t1 := T (half3 y - 3^n*half3 x)
      have t2 := T (half3 (y + 3^n*(3^m*p)) - 3^n*half3 (x + 3^m*p))
      have t3 := T (half3 (y + 3^n*(3^m*p^2)) - 3^n*half3 (x + 3^m*p^2))
      have t4 := T (half3 (y + 3^n*(3^m*(p+p^2))) - 3^n*half3 (x + 3^m*(p+p^2)))
      simp only [Nat.sub_self, if_true]; omega
    by_cases h2 : w = 2
    · subst h2
      have hF : ∀ x', ¬ Even x' → tau a (half3 (3^n*x' + p*c1) - 3^n*half3 x') =
          (fun e => tau a (d3 (3*(p*c1) - ((-1)^n + 3^n)*e))) (u x') := by
        intro x' hx'
        obtain ⟨x1, y1, h1, h2, h4⟩ := bridge4 n x' (p*c1) hx' hv
        have hm := half3_spec hx'
        have hm2 := half3_spec (clock2_b n x' _ hx' hv).1
        have : half3 x' = x1 := by rw [← d3_p h1, d3_p hm]
        have h5 : half3 (3^n*x' + p*c1) = y1 := by rw [← d3_p h2, d3_p hm2]
        simp only; rw [this, h5, d3_p h4]
      rw [sum_units (fun e => tau a (d3 (3*(p*c1) - ((-1)^n + 3^n)*e))) hF]
      obtain ⟨u0, hu0, ⟨_, a1, b1⟩, ⟨_, a2, b2⟩, ⟨_, a3, b3⟩, ⟨_, a4, b4⟩⟩ := clock4 n _ hv
      rw [← units4' (fun e => tau a (d3 (3*(p*c1) - ((-1)^n + 3^n)*e))) hu0]
      rw [d3_p a1, d3_p a2, d3_p a3, d3_p a4, tau_lt b2 (by omega), tau_lt b3 (by omega), tau_lt b4 (by omega)]
      rename_i c' _ _ _
      have := T c'
      simp; omega
    · have h3 : ValGe 3 (p*c1) := by
        obtain ⟨s, hs, _⟩ := hv
        obtain ⟨b, rfl⟩ : ∃ b, w = b+3 := ⟨w-3, by omega⟩
        exact ⟨p^b*s, by rw [hs]; grind⟩
      have hF : ∀ x', ¬ Even x' → tau a (half3 (3^n*x' + p*c1) - 3^n*half3 x') =
          (fun _ => if w - 3 = 0 then 0 else w-3+a+3) (u x') := by
        intro x' hx'
        obtain ⟨x1, y1, h1, h2, h4⟩ := bridge3 n x' (p*c1) hx' h3
        have hm := half3_spec hx'
        have hm2 := half3_spec (clock2_a n x' _ hx' h3).1
        have : half3 x' = x1 := by rw [← d3_p h1, d3_p hm]
        have h5 : half3 (3^n*x' + p*c1) = y1 := by rw [← d3_p h2, d3_p hm2]
        obtain ⟨c', h6, h7⟩ := clock3_lt a w _ _ (u x') hg hv (by omega) hw
        rw [this, h5, ClockStep.unique h4 h6, tau_lt h7 (by omega)]
      rw [sum_units (fun _ => if w - 3 = 0 then 0 else w-3+a+3) hF]
      repeat' split
      all_goals omega

/-- a = v((-1)^n - 3^n) for n ≥ 1 -/
theorem ex_a (n : Nat) (hn : 1 ≤ n) : ∃ a, 4 ≤ a ∧ a ≤ 2*n+2 ∧ Val a ((-1:G)^n - 3^n) := by
  have factor_two : ∀ n, 1 ≤ n → ∃ j q, q % 2 = 1 ∧ n = 2^j*q := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases h : n % 2 = 1
      · exact ⟨0, n, h, by simp⟩
      · obtain ⟨j, q, h1, h2⟩ := ih (n/2) (by omega) (by omega)
        exact ⟨j+1, q, h1, by rw [Nat.pow_succ]; have : n = n/2*2 := by omega
                              rw [this, h2]; grind⟩
  obtain ⟨j, q, hq, hk⟩ := factor_two n hn
  cases j with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by simp at hk; omega⟩
    exact ⟨4, by omega, by omega, clock1_odd m⟩
  | succ j =>
    refine ⟨4+2*(j+1), by omega, ?_, clock1_even (j+1) n q (by omega) hq hk⟩
    have : j < 2^j := Nat.lt_two_pow_self
    have h2 : 2^(j+1) ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.pow_succ] at h2; omega
end G

/-! ### The function W that decreases on average -/
namespace Fz
/-- 0.98^n -/
def R : Nat → Rat
  | 0 => 1
  | n+1 => 98/100 * R n
theorem R_pos (n : Nat) : 0 < R n ∧ R n ≤ 1 := by
  induction n with
  | zero => simp only [R]; grind
  | succ n ih => simp only [R]; grind
def nR (n : Nat) : Rat := (n:Rat) * R n
theorem nR_succ (n : Nat) : nR (n+1) = 98/100 * nR n + 98/100 * R n := by
  have e : ((n+1:Nat):Rat) = (n:Rat)+1 := by grind
  unfold nR; rw [e]; simp only [R]; grind
theorem nR_nn (n : Nat) : 0 ≤ nR n := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le n) (Rat.le_of_lt (R_pos n).1)
/-- level part: concave, grows at least like n -/
def gg (n : Nat) : Rat := n + 3400000 - (17000*nR n + 3400000*R n)
theorem gg_ge (n : Nat) : (n:Rat) ≤ gg n := by
  have : 17000*nR n + 3400000*R n ≤ 3400000 := by
    induction n with
    | zero => simp only [nR, R]; grind
    | succ n ih => rw [nR_succ]; simp only [R]; have := nR_nn n; have := R_pos n; grind
  unfold gg; grind
theorem gg_nn (n : Nat) : 0 ≤ gg n := by
  have := gg_ge n; have : (0:Rat) ≤ (n:Rat) := by exact_mod_cast Nat.zero_le n
  grind
/-- cost per digit -/
def N (i : Nat) : Rat := 2/5 * R i
/-- bound on the cost of waiting at levels i, i+1 -/
def E (i : Nat) : Rat := 2/5 * (4*nR i + 12*R i)
def F1 (a b : Nat) : Rat := 3/4*gg a + 1/4*gg b + 7/2*N (min a b) + E (min a b)
def F2 (a b : Nat) : Rat := 1/2*gg a + 1/2*gg b + 5*N (min a b) + E (min a b)
theorem F_nn (a b : Nat) : 0 ≤ F1 a b ∧ 0 ≤ F2 a b ∧ 0 ≤ N (min a b) := by
  have := gg_nn a; have := gg_nn b; have := R_pos (min a b); have := nR_nn (min a b)
  unfold F1 F2 E N; grind
/-- active step at level n+1 -/
theorem att (n : Nat) (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    F2 n (n+1) + F2 (n+2) (n+1) + (55/100*(7072/10000*(3*P+1)) + 7072/10000*Q)*R n
      + (7072/10000*P + 55/100*(7072/10000*(3*Q+1)))*R (n+2) ≤ 2*(gg (n+1) + (P+Q)*R (n+1)) := by
  have e : ((n+1:Nat):Rat) = (n:Rat)+1 := by grind
  have e2 : ((n+2:Nat):Rat) = (n:Rat)+2 := by grind
  unfold F2 E N gg
  rw [show min n (n+1) = n by omega, show min (n+2) (n+1) = n+1 by omega, nR_succ (n+1), nR_succ n, e, e2]
  simp only [R]
  have h1 := R_pos n; have h2 := nR_nn n
  have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
  have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
  generalize R n = r at *; generalize nR n = s at *; generalize (n:Rat) = x at *
  grind
/-- threshold -/
def us : Rat := 3000000
/-- active step at level 0 -/
theorem att0 (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : us ≤ P + Q) :
    F2 1 0 + F2 1 0 + (55/100*(7072/10000*(3*P+1)) + 7072/10000*Q)*R 1
      + (7072/10000*P + 55/100*(7072/10000*(3*Q+1)))*R 1 ≤ 2*(gg 0 + (P+Q)*R 0) := by
  unfold F2 E N gg us at *
  rw [show min 1 0 = 0 by omega, nR_succ 0]
  simp only [R, nR]
  grind
/-- two orbits: one with two pending divisions (P), the other one free (Q) -/
theorem f2 (a b : Nat) (hab : b = a+1 ∨ a = b+1) (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    F1 a b + F1 b a + N (min b a) + (74/100*(7072/10000*P) + 7072/10000*Q)*R a
      + (74/100*(7072/10000*P) + 55/100*(7072/10000*(3*Q+1)))*R b ≤ 2*(F2 a b + (55/100*P+Q)*R a) := by
  rcases hab with rfl | rfl
  · unfold F1 F2 E N
    rw [show min a (a+1) = a by omega, show min (a+1) a = a by omega]
    simp only [R]
    have h1 := R_pos a; have h2 := nR_nn a
    have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
    have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
    grind
  · unfold F1 F2 E N
    rw [show min b (b+1) = b by omega, show min (b+1) b = b by omega]
    simp only [R]
    have h1 := R_pos b; have h2 := nR_nn b
    have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
    have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
    grind
/-- one pending division (P), the other one free (Q) -/
theorem f1 (a b : Nat) (hab : b = a+1 ∨ a = b+1) (P Q C : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hC : C ≤ 2/5*(4*nR a + 8*R a)) :
    gg a + C + F2 b a + (7072/10000*P + 7072/10000*Q)*R a
      + (7072/10000*P + 55/100*(7072/10000*(3*Q+1)))*R b ≤ 2*(F1 a b + (74/100*P+Q)*R a) := by
  rcases hab with rfl | rfl
  · unfold F1 F2 E N
    rw [show min a (a+1) = a by omega, show min (a+1) a = a by omega]
    simp only [R]
    have h1 := R_pos a; have h2 := nR_nn a
    have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
    have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
    grind
  · rw [nR_succ] at hC
    unfold F1 F2 E N
    rw [show min b (b+1) = b by omega, show min (b+1) b = b by omega]
    simp only [R] at *
    have h1 := R_pos b; have h2 := nR_nn b
    have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
    have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
    grind
/-- waiting at level n ≠ 0: count with the cost per digit -/
theorem wait_ineq (n : Nat) (P Q : Rat) (t0 t1 t2 : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : 4*t1 + t2 + 16 ≤ 8*t0) :
    (7072/10000*P + 7072/10000*Q)*R n + N n*t1
     + (4*((7072/10000*(7072/10000*(7072/10000*(3*P+1))) + 7072/10000*(7072/10000*(7072/10000*(3*Q+1))))*R n) + N n*t2)/4
      ≤ 2*((P+Q)*R n + N n*t0) := by
  have h1 := R_pos n
  have h3 := Rat.mul_nonneg hP (Rat.le_of_lt h1.1)
  have h4 := Rat.mul_nonneg hQ (Rat.le_of_lt h1.1)
  have h5 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt h1.1)
  unfold N; grind
end Fz

namespace G
open Classical
/-- a = v((-1)^n - 3^n) -/
noncomputable def av (n : Nat) : Nat := if h : 1 ≤ n then (ex_a n h).choose else 0
theorem av_spec (n : Nat) (h : 1 ≤ n) : 4 ≤ av n ∧ av n ≤ 2*n+2 ∧ Val (av n) ((-1:G)^n - 3^n) := by
  unfold av; rw [dif_pos h]; exact (ex_a n h).choose_spec
/-- distance between the numbers of multiplications -/
def lv (m m' : Nat) : Nat := (m-m')+(m'-m)
theorem lv_sym (m m' : Nat) : lv m m' = lv m' m := by unfold lv; omega
def wt (r : Nat) : Rat := if r = 0 then 1 else if r = 1 then 74/100 else 55/100
def sc (o o' : Orb) : G := if o.m ≤ o'.m then o'.v - 3^(o'.m-o.m)*o.v else o.v - 3^(o.m-o'.m)*o'.v
noncomputable def clk (o o' : Orb) : Rat :=
  if lv o.m o'.m = 0 then 0 else Fz.N (lv o.m o'.m) * (tau (av (lv o.m o'.m)) (sc o o') : Nat)
noncomputable def W0 (o o' : Orb) : Rat :=
  (wt o.r*o.P + wt o'.r*o'.P) * Fz.R (lv o.m o'.m) +
  (if o.r = 0 then
    (if o'.r = 0 then Fz.gg (lv o.m o'.m) + clk o o'
     else if o'.r = 1 then Fz.F1 (lv o.m o'.m) (lv (o.m+1) o'.m)
     else Fz.F2 (lv o.m o'.m) (lv (o.m+1) o'.m))
  else if o'.r = 0 then
    (if o.r = 1 then Fz.F1 (lv o.m o'.m) (lv o.m (o'.m+1)) else Fz.F2 (lv o.m o'.m) (lv o.m (o'.m+1)))
  else if o.r = o'.r then 0
  else if o.r = 1 then Fz.F1 (lv o.m o'.m) (lv (o.m+1) o'.m) + Fz.N (min (lv o.m o'.m) (lv (o.m+1) o'.m))
  else Fz.F1 (lv o.m o'.m) (lv o.m (o'.m+1)) + Fz.N (min (lv o.m o'.m) (lv o.m (o'.m+1))))
theorem clk_sym (o o' : Orb) : clk o o' = clk o' o := by
  unfold clk; rw [lv_sym o'.m o.m]
  split
  · rfl
  · rename_i h
    have : sc o o' = sc o' o := by
      unfold sc; unfold lv at h
      by_cases h1 : o.m ≤ o'.m
      · rw [if_pos h1, if_neg (by omega)]
      · rw [if_neg h1, if_pos (by omega)]
    rw [this]
theorem W0_sym (o o' : Orb) (h : o.r ≤ 2) (h' : o'.r ≤ 2) : W0 o o' = W0 o' o := by
  obtain ⟨v, r, m, P⟩ := o; obtain ⟨v', r', m', P'⟩ := o'
  have hc := clk_sym ⟨v, r, m, P⟩ ⟨v', r', m', P'⟩
  unfold W0; simp only at *
  rw [hc, lv_sym m m', lv_sym (m+1) m', lv_sym m (m'+1), Rat.add_comm (wt r*P)]
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have : r' = 0 ∨ r' = 1 ∨ r' = 2 := by omega
  rcases ‹r = 0 ∨ r = 1 ∨ r = 2› with rfl | rfl | rfl <;> rcases ‹r' = 0 ∨ r' = 1 ∨ r' = 2› with rfl | rfl | rfl <;> simp

/-- W on the node (t, z): for the two states in which both are busy in the same way we look ahead -/
noncomputable def W (a : G) (P : Rat) (b : G) (Q : Rat) (t : Nat) (z : G) : Rat :=
  if (orb a P z t).r = 1 ∧ (orb b Q z t).r = 1 then
    (W0 (orb a P z (t+1)) (orb b Q z (t+1)) + W0 (orb a P (z+p^t) (t+1)) (orb b Q (z+p^t) (t+1)))/2
  else if (orb a P z t).r = 2 ∧ (orb b Q z t).r = 2 then
    (W0 (orb a P z (t+2)) (orb b Q z (t+2)) + W0 (orb a P (z+p^(t+1)) (t+2)) (orb b Q (z+p^(t+1)) (t+2))
     + W0 (orb a P (z+p^t) (t+2)) (orb b Q (z+p^t) (t+2))
     + W0 (orb a P (z+p^t+p^(t+1)) (t+2)) (orb b Q (z+p^t+p^(t+1)) (t+2)))/4
  else W0 (orb a P z t) (orb b Q z t)
theorem orb_r2 (a : G) (P : Rat) (z : G) (t : Nat) : (orb a P z t).r ≤ 2 := by
  rcases orb_r a P z t with h | h | h <;> omega
theorem W_sym (a : G) (P : Rat) (b : G) (Q : Rat) (t : Nat) (z : G) : W a P b Q t z = W b Q a P t z := by
  have h := fun z t => W0_sym (orb a P z t) (orb b Q z t) (orb_r2 ..) (orb_r2 ..)
  unfold W; simp only [h, and_comm]
theorem orb_P (a : G) (P : Rat) (hP : 0 ≤ P) (z : G) (t : Nat) : 0 ≤ (orb a P z t).P := by
  induction t with
  | zero => exact hP
  | succ t ih => 
    simp only [orb]; generalize orb a P z t = o at *
    unfold stp κ; split <;> split <;> simp only <;> grind
theorem N_nn (n : Nat) : 0 ≤ Fz.N n := by unfold Fz.N; have := Fz.R_pos n; grind
theorem clk_nn (o o' : Orb) : 0 ≤ clk o o' := by
  unfold clk; split
  · grind
  · exact Rat.mul_nonneg (N_nn _) (by exact_mod_cast Nat.zero_le _)
theorem clk_le (o o' : Orb) : clk o o' ≤ 2/5*(4*Fz.nR (lv o.m o'.m) + 8*Fz.R (lv o.m o'.m)) := by
  have h1 := Fz.R_pos (lv o.m o'.m); have h2 := Fz.nR_nn (lv o.m o'.m)
  unfold clk; split
  · grind
  · rename_i h
    have h3 := (av_spec (lv o.m o'.m) (by omega)).2.1
    have h4 := tau_le (av (lv o.m o'.m)) (sc o o')
    have h5 : tau (av (lv o.m o'.m)) (sc o o') ≤ 4*(lv o.m o'.m) + 8 := by omega
    generalize tau (av (lv o.m o'.m)) (sc o o') = x at *
    generalize lv o.m o'.m = n at *
    have h6 : (x:Rat) ≤ ((4*n+8:Nat):Rat) := by exact_mod_cast h5
    have h7 : ((4*n+8:Nat):Rat) = 4*(n:Rat)+8 := by grind
    rw [h7] at h6
    have := Rat.mul_le_mul_of_nonneg_left h6 (N_nn n)
    unfold Fz.N Fz.nR at *; grind
theorem W0_nn (o o' : Orb) (_ : 0 ≤ o.P) (_ : 0 ≤ o'.P) :
    (wt o.r*o.P + wt o'.r*o'.P) * Fz.R (lv o.m o'.m) ≤ W0 o o' := by
  have hc := clk_nn o o'
  have hg := Fz.gg_nn (lv o.m o'.m)
  have h1 := Fz.F_nn (lv o.m o'.m) (lv (o.m+1) o'.m)
  have h2 := Fz.F_nn (lv o.m o'.m) (lv o.m (o'.m+1))
  unfold W0
  repeat' split
  all_goals grind

theorem orb_free {a : G} {P : Rat} {z : G} {t : Nat} (h : (orb a P z t).r = 0) (s : G) :
    orb a P (z+p^t*s) t = ⟨(orb a P z t).v + 3^(orb a P z t).m*s, 0, (orb a P z t).m, (orb a P z t).P⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := orb_shift a P z t s
  rcases h4 with h4 | h4 | h4
  · cases ho : orb a P (z+p^t*s) t with
    | mk v r m P' => rw [ho] at h1 h2 h3 h4; simp only at *; rw [h4.2, h3, h2, h1, h]
  · omega
  · omega
theorem orb_rmP (a : G) (P : Rat) (z : G) (t : Nat) (s : G) :
    (orb a P (z+p^t*s) t).r = (orb a P z t).r ∧ (orb a P (z+p^t*s) t).m = (orb a P z t).m ∧
    (orb a P (z+p^t*s) t).P = (orb a P z t).P :=
  let h := orb_shift a P z t s; ⟨h.1, h.2.1, h.2.2.1⟩
theorem flip {v : G} (m : Nat) : Even (v + 3^m*1) ↔ ¬ Even v := by
  obtain ⟨q, h | h⟩ := pow3m m <;> rw [h]
  · rw [show v + (1+p^3*q)*1 = v + 1 + p*(p^2*q) by grind]; unfold Even; simp; omega
  · rw [show v + (-1+p^3*q)*1 = v + -1 + p*(p^2*q) by grind]; unfold Even; simp; omega

/-- step when both are busy in the same way -/
theorem sup22 {a b : G} {P Q : Rat} {t : Nat} {z : G} (h : (orb a P z t).r = 2) (h' : (orb b Q z t).r = 2) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) = 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have r1 : (orb a P z (t+1)).r = 1 := by simp [orb, stp, h]
  have r2 : (orb b Q z (t+1)).r = 1 := by simp [orb, stp, h']
  have r3 : (orb a P (z+p^t) (t+1)).r = 1 := by simp [orb, stp, e, (orb_rmP a P z t 1).1, h]
  have r4 : (orb b Q (z+p^t) (t+1)).r = 1 := by simp [orb, stp, e, (orb_rmP b Q z t 1).1, h']
  unfold W; simp only [h, h', r1, r2, r3, r4]
  simp; grind
theorem W_free {a b : G} {P Q : Rat} {t : Nat} {z : G} 
    (h : (orb a P z t).r = 0 ∨ (orb b Q z t).r = 0 ∨ (orb a P z t).r ≠ (orb b Q z t).r) : W a P b Q t z = W0 (orb a P z t) (orb b Q z t) := by
  unfold W; rw [if_neg (by omega), if_neg (by omega)]
theorem sup11 {a b : G} {P Q : Rat} {t : Nat} {z : G} (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 1) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) = 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have r1 : (orb a P z (t+1)).r = 0 := by simp [orb, stp, h]
  have r3 : (orb a P (z+p^t) (t+1)).r = 0 := by simp [orb, stp, e, (orb_rmP a P z t 1).1, h]
  rw [W_free (.inl r1), W_free (.inl r3)]
  unfold W; rw [if_pos ⟨h, h'⟩]; grind

theorem lv_cases (m m' : Nat) : lv m (m'+1) = lv m m' + 1 ∨ lv m m' = lv m (m'+1) + 1 := by unfold lv; omega
theorem lv_ss (m m' : Nat) : lv (m+1) (m'+1) = lv m m' := by unfold lv; omega

/-- the first has 2 pending divisions, the second is free -/
theorem sup20 {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 2) (h' : (orb b Q z t).r = 0) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have f := orb_free h' 1
  have g := orb_rmP a P z t 1
  rw [← e] at f g
  rw [W_free (z := z) (t := t) (by omega)]
  have key : ∀ ζ v, (orb a P ζ t).r = 2 → (orb a P ζ t).m = (orb a P z t).m → (orb a P ζ t).P = (orb a P z t).P →
      orb b Q ζ t = ⟨v, 0, (orb b Q z t).m, (orb b Q z t).P⟩ →
      W a P b Q (t+1) ζ = if Even v then 
        Fz.F1 (lv (orb a P z t).m (orb b Q z t).m) (lv (orb a P z t).m ((orb b Q z t).m+1)) + 
        (74/100*(7072/10000*(orb a P z t).P) + 7072/10000*(orb b Q z t).P)*Fz.R (lv (orb a P z t).m (orb b Q z t).m)
      else Fz.F1 (lv (orb a P z t).m ((orb b Q z t).m+1)) (lv (orb a P z t).m (orb b Q z t).m) +
        Fz.N (min (lv (orb a P z t).m ((orb b Q z t).m+1)) (lv (orb a P z t).m (orb b Q z t).m)) +
        (74/100*(7072/10000*(orb a P z t).P) + 55/100*(7072/10000*(3*(orb b Q z t).P+1)))*Fz.R (lv (orb a P z t).m ((orb b Q z t).m+1)) := by
    intro ζ v h1 h2 h3 h4
    by_cases hv : Even v
    · rw [if_pos hv, W_free (by simp [orb, h4, stp, hv])]
      simp [W0, orb, stp, h1, h2, h3, h4, hv, wt, κ]; grind
    · rw [if_neg hv, W_free (by simp [orb, h4, stp, hv, h1])]
      simp [W0, orb, stp, h1, h2, h3, h4, hv, wt, κ, lv_ss]; grind
  have k1 := key z (orb b Q z t).v h rfl rfl (by cases ho : orb b Q z t; rw [ho] at h'; simp only at h'; rw [h'])
  have k2 := key (z+p^t) _ (by omega) g.2.1 g.2.2 f
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  have m := Fz.f2 _ _ (lv_cases (orb a P z t).m (orb b Q z t).m) _ _ p1 p2
  have w0 : W0 (orb a P z t) (orb b Q z t) = Fz.F2 (lv (orb a P z t).m (orb b Q z t).m) (lv (orb a P z t).m ((orb b Q z t).m+1))
     + (55/100*(orb a P z t).P + (orb b Q z t).P)*Fz.R (lv (orb a P z t).m (orb b Q z t).m) := by
    simp [W0, h, h', wt]; grind
  rw [k1, k2, w0]
  by_cases hv : Even (orb b Q z t).v
  · rw [if_pos hv, if_neg (fun h => fl.1 h hv)]; grind
  · rw [if_neg hv, if_pos (fl.2 hv)]; grind

/-- the first has 1 pending division, the second is free -/
theorem sup10 {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 0) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have f := orb_free h' 1
  have g := orb_rmP a P z t 1
  rw [← e] at f g
  rw [W_free (z := z) (t := t) (by omega)]
  have key : ∀ ζ v, (orb a P ζ t).r = 1 → (orb a P ζ t).m = (orb a P z t).m → (orb a P ζ t).P = (orb a P z t).P →
      orb b Q ζ t = ⟨v, 0, (orb b Q z t).m, (orb b Q z t).P⟩ →
      (Even v → ∃ C, C ≤ 2/5*(4*Fz.nR (lv (orb a P z t).m (orb b Q z t).m) + 8*Fz.R (lv (orb a P z t).m (orb b Q z t).m)) ∧ 
       W a P b Q (t+1) ζ = 
        Fz.gg (lv (orb a P z t).m (orb b Q z t).m) + C + 
        (7072/10000*(orb a P z t).P + 7072/10000*(orb b Q z t).P)*Fz.R (lv (orb a P z t).m (orb b Q z t).m)) ∧
      (¬ Even v → W a P b Q (t+1) ζ = Fz.F2 (lv (orb a P z t).m ((orb b Q z t).m+1)) (lv (orb a P z t).m (orb b Q z t).m) +
        (7072/10000*(orb a P z t).P + 55/100*(7072/10000*(3*(orb b Q z t).P+1)))*Fz.R (lv (orb a P z t).m ((orb b Q z t).m+1))) := by
    intro ζ v h1 h2 h3 h4
    constructor
    · intro hv
      rw [W_free (by simp [orb, h4, stp, hv])]
      refine ⟨clk (orb a P ζ (t+1)) (orb b Q ζ (t+1)), ?_, ?_⟩
      · have := clk_le (orb a P ζ (t+1)) (orb b Q ζ (t+1))
        have e1 : (orb a P ζ (t+1)).m = (orb a P z t).m := by simp [orb, stp, h1, h2]
        have e2 : (orb b Q ζ (t+1)).m = (orb b Q z t).m := by simp [orb, stp, h4, hv]
        rwa [e1, e2] at this
      · generalize hc : clk (orb a P ζ (t+1)) (orb b Q ζ (t+1)) = C
        unfold W0; rw [hc]
        simp [orb, stp, h1, h2, h3, h4, hv, wt, κ]; grind
    · intro hv
      rw [W_free (by simp [orb, h4, stp, hv, h1])]
      simp [W0, orb, stp, h1, h2, h3, h4, hv, wt, κ, lv_ss]; grind
  have k1 := key z (orb b Q z t).v h rfl rfl (by cases ho : orb b Q z t; rw [ho] at h'; simp only at h'; rw [h'])
  have k2 := key (z+p^t) _ (by omega) g.2.1 g.2.2 f
  have fl := flip (v := (orb b Q z t).v) (orb b Q z t).m
  have m := fun C => Fz.f1 _ _ (lv_cases (orb a P z t).m (orb b Q z t).m) _ _ C p1 p2
  have w0 : W0 (orb a P z t) (orb b Q z t) = Fz.F1 (lv (orb a P z t).m (orb b Q z t).m) (lv (orb a P z t).m ((orb b Q z t).m+1))
     + (74/100*(orb a P z t).P + (orb b Q z t).P)*Fz.R (lv (orb a P z t).m (orb b Q z t).m) := by
    simp [W0, h, h', wt]; grind
  rw [w0]
  by_cases hv : Even (orb b Q z t).v
  · obtain ⟨C, hC, k⟩ := k1.1 hv
    rw [k, k2.2 (fun h => fl.1 h hv)]; have := m C hC; grind
  · obtain ⟨C, hC, k⟩ := k2.1 (fl.2 hv)
    rw [k, k1.2 hv]; have := m C hC; grind

/-- the first has 1 pending division, the second has 2 -/
theorem sup12 {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 1) (h' : (orb b Q z t).r = 2) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have g := orb_rmP a P z t 1
  have g' := orb_rmP b Q z t 1
  rw [← e] at g g'
  rw [W_free (z := z) (t := t) (by omega), W_free (by simp [orb, stp, h]), W_free (by simp [orb, stp, h, g.1])]
  have hn := (Fz.F_nn (lv (orb a P z t).m (orb b Q z t).m) (lv ((orb a P z t).m+1) (orb b Q z t).m)).2.2
  have r := Fz.R_pos (lv (orb a P z t).m (orb b Q z t).m)
  have q1 := Rat.mul_nonneg p1 (Rat.le_of_lt r.1)
  have q2 := Rat.mul_nonneg p2 (Rat.le_of_lt r.1)
  simp [W0, orb, stp, h, h', g.1, g.2.1, g.2.2, g'.1, g'.2.1, g'.2.2, wt, κ]
  grind
end G

namespace G
open Classical
theorem orb3 {a : G} {P : Rat} {z : G} {t : Nat} (h : (orb a P z t).r = 0) (ho : ¬ Even (orb a P z t).v) (w : G) :
    orb a P (z+p^t*(p*w)) (t+3) = ⟨half3 ((orb a P z t).v + 3^(orb a P z t).m*(p*w)), 0, (orb a P z t).m+1,
      κ*(κ*(κ*(3*(orb a P z t).P+1)))⟩ := by
  have := orb_free h (p*w)
  have h2 : ¬ Even ((orb a P z t).v + 3^(orb a P z t).m*(p*w)) := by
    rw [show (orb a P z t).v + 3^(orb a P z t).m*(p*w) = (orb a P z t).v + p*(3^(orb a P z t).m*w) by grind]
    exact odd_shift ho _
  simp [orb, this, stp, h2]

/-- value of W in a free state -/
theorem W0_free (v v' : G) (m m' : Nat) (P Q : Rat) :
    W0 ⟨v,0,m,P⟩ ⟨v',0,m',Q⟩ = (P+Q)*Fz.R (lv m m') + Fz.gg (lv m m') + clk ⟨v,0,m,P⟩ ⟨v',0,m',Q⟩ := by
  simp [W0, wt]; grind
theorem clk_pos (v v' : G) (m n : Nat) (P Q : Rat) (hn : 1 ≤ n) :
    clk ⟨v,0,m,P⟩ ⟨v',0,m+n,Q⟩ = Fz.N n * (tau (av n) (v' - 3^n*v) : Nat) := by
  have : lv m (m+n) = n := by unfold lv; omega
  unfold clk sc; simp only [this]; rw [if_neg (by omega), if_pos (by omega), show m+n-m = n by omega]
theorem clk_0 (v v' : G) (m : Nat) (P Q : Rat) :
    clk ⟨v,0,m,P⟩ ⟨v',0,m,Q⟩ = 0 := by simp [clk, lv]
theorem mk_eta {o : Orb} (h : o.r = 0) : o = ⟨o.v, 0, o.m, o.P⟩ := by cases o; simp at h; simp [h]

/-- even children: node ζ -/
theorem childP {a b : G} {P Q : Rat} {t : Nat} {ζ : G} (h : (orb a P ζ t).r = 0) (h' : (orb b Q ζ t).r = 0)
    (e : Even (orb a P ζ t).v) (e' : Even (orb b Q ζ t).v) :
    W a P b Q (t+1) ζ = W0 ⟨halve (orb a P ζ t).v, 0, (orb a P ζ t).m, κ*(orb a P ζ t).P⟩
      ⟨halve (orb b Q ζ t).v, 0, (orb b Q ζ t).m, κ*(orb b Q ζ t).P⟩ := by
  rw [W_free (by simp [orb, stp, h, e])]; simp [orb, stp, h, h', e, e']
noncomputable def ram (x y : G) (m m' : Nat) (P Q : Rat) (w : G) : Rat :=
  W0 ⟨half3 (x + 3^m*w), 0, m+1, κ*(κ*(κ*(3*P+1)))⟩ ⟨half3 (y + 3^m'*w), 0, m'+1, κ*(κ*(κ*(3*Q+1)))⟩
theorem childD {a b : G} {P Q : Rat} {t : Nat} {ζ : G} (h : (orb a P ζ t).r = 0) (h' : (orb b Q ζ t).r = 0)
    (e : ¬ Even (orb a P ζ t).v) (e' : ¬ Even (orb b Q ζ t).v) :
    W a P b Q (t+1) ζ = (ram (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P 0
     + ram (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P (p^2)
     + ram (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P p
     + ram (orb a P ζ t).v (orb b Q ζ t).v (orb a P ζ t).m (orb b Q ζ t).m (orb a P ζ t).P (orb b Q ζ t).P (p+p^2))/4 := by
  have r1 : (orb a P ζ (t+1)).r = 2 := by simp [orb, stp, h, e]
  have r2 : (orb b Q ζ (t+1)).r = 2 := by simp [orb, stp, h', e']
  unfold W; rw [if_neg (by omega), if_pos ⟨r1, r2⟩]
  have e0 : ζ = ζ + p^t*(p*0) := by grind
  have e1 : ζ + p^(t+1+1) = ζ + p^t*(p*p) := by grind
  have e2 : ζ + p^(t+1) = ζ + p^t*(p*1) := by grind
  have e3 : ζ + p^(t+1) + p^(t+1+1) = ζ + p^t*(p*(1+p)) := by grind
  have a0 := orb3 h e 0; have b0 := orb3 h' e' 0
  rw [← e0] at a0 b0
  rw [show t+1+2 = t+3 by omega, e3, e1, e2, a0, b0, orb3 h e, orb3 h' e', orb3 h e, orb3 h' e', orb3 h e, orb3 h' e']
  rw [show p*(0:G) = 0 by decide, show p*p = p^2 by decide, show p*(1:G) = p by decide, show p*(1+p) = p+p^2 by decide]
  rfl

/-- same parity: (xe, ye) even and (xo, yo) odd with the same gap -/
theorem sameParity (xe ye xo yo : G) (m n : Nat) (P Q : Rat) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (he : Even xe) (he' : Even ye) (ho : ¬ Even xo)
    (hs : ye - 3^n*xe = yo - 3^n*xo) (hG : n = 0 → Fz.us ≤ P + Q) :
    W0 ⟨halve xe, 0, m, κ*P⟩ ⟨halve ye, 0, m+n, κ*Q⟩ +
    (ram xo yo m (m+n) P Q 0 + ram xo yo m (m+n) P Q (p^2) + ram xo yo m (m+n) P Q p + ram xo yo m (m+n) P Q (p+p^2))/4
     ≤ 2*W0 ⟨xe, 0, m, P⟩ ⟨ye, 0, m+n, Q⟩ ∧ clk ⟨xe, 0, m, P⟩ ⟨ye, 0, m+n, Q⟩ = clk ⟨xo, 0, m, P⟩ ⟨yo, 0, m+n, Q⟩ := by
  have L : lv m (m+n) = n := by unfold lv; omega
  have L' : lv (m+1) (m+n+1) = n := by unfold lv; omega
  unfold ram; simp only [W0_free, L, L']
  by_cases hn : n = 0
  · subst hn
    have := hG rfl
    simp only [Nat.add_zero, clk_0]
    simp only [Fz.R, Fz.us, κ] at *
    refine ⟨?_, trivial⟩
    have := Fz.gg_nn 0
    grind
  · have hn : 1 ≤ n := by omega
    obtain ⟨a1, _, a3⟩ := av_spec n hn
    have hc : Even (ye - 3^n*xe) := by
      obtain ⟨s, rfl⟩ := (even_iff _).1 he; obtain ⟨t, rfl⟩ := (even_iff _).1 he'
      exact (even_iff _).2 ⟨t - 3^n*s, by grind⟩
    have hd : halve ye - 3^n*halve xe = halve (ye - 3^n*xe) := by
      obtain ⟨s, rfl⟩ := (even_iff _).1 he; obtain ⟨t, rfl⟩ := (even_iff _).1 he'
      rw [show p*t - 3^n*(p*s) = p*(t - 3^n*s) by grind, dim_p, dim_p, dim_p]
    have k := clock (av n) n m xo yo (ye - 3^n*xe) a1 a3 ho (by rw [hs]; grind) hc
    have pp : ∀ w : G, (3:G)^(m+n)*w = 3^n*(3^m*w) := fun w => by grind
    have z0 : ∀ x : G, x + 3^m*0 = x := fun x => by grind
    have z1 : ∀ x : G, x + 3^n*(3^m*0) = x := fun x => by grind
    simp only [show m+n+1 = m+1+n by omega, clk_pos _ _ _ _ _ _ hn, hd, pp, z0, z1]
    refine ⟨?_, by rw [hs]⟩
    generalize tau (av n) (halve (ye - 3^n*xe)) = t1 at *
    generalize tau (av n) (ye - 3^n*xe) = t0 at *
    generalize tau (av n) (half3 yo - 3^n*half3 xo) = s1 at *
    generalize tau (av n) (half3 (yo + 3^n*(3^m*p)) - 3^n*half3 (xo + 3^m*p)) = s2 at *
    generalize tau (av n) (half3 (yo + 3^n*(3^m*p^2)) - 3^n*half3 (xo + 3^m*p^2)) = s3 at *
    generalize tau (av n) (half3 (yo + 3^n*(3^m*(p+p^2))) - 3^n*half3 (xo + 3^m*(p+p^2))) = s4 at *
    have k2 : ((4*t1 + (s1+s2+s3+s4) + 16 : Nat):Rat) ≤ ((8*t0:Nat):Rat) := by exact_mod_cast k
    have k3 : 4*(t1:Rat) + ((s1:Rat)+s2+s3+s4) + 16 ≤ 8*(t0:Rat) := by grind
    have := Fz.wait_ineq n P Q t0 t1 _ hP hQ k3
    unfold κ; grind

theorem childM {a b : G} {P Q : Rat} {t : Nat} {ζ : G} (h : (orb a P ζ t).r = 0) (h' : (orb b Q ζ t).r = 0)
    (e : ¬ Even (orb a P ζ t).v) (e' : Even (orb b Q ζ t).v) :
    W a P b Q (t+1) ζ = Fz.F2 (lv ((orb a P ζ t).m+1) (orb b Q ζ t).m) (lv (orb a P ζ t).m (orb b Q ζ t).m) +
      (55/100*(7072/10000*(3*(orb a P ζ t).P+1)) + 7072/10000*(orb b Q ζ t).P)*Fz.R (lv ((orb a P ζ t).m+1) (orb b Q ζ t).m) := by
  rw [W_free (by simp [orb, stp, h', e'])]; simp [W0, orb, stp, h, h', e, e', wt, κ, lv_ss]; grind

/-- both free -/
theorem sup00 {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : (orb a P z t).r = 0) (h' : (orb b Q z t).r = 0) (hm : (orb a P z t).m ≤ (orb b Q z t).m)
    (hG : (orb a P z t).m = (orb b Q z t).m → Fz.us ≤ (orb a P z t).P + (orb b Q z t).P) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have e : z + p^t = z + p^t*1 := by grind
  have p1 := orb_P a P hP z t; have p2 := orb_P b Q hQ z t
  have f := orb_free h 1; have f' := orb_free h' 1
  rw [← e] at f f'
  have s1 : (orb a P (z+p^t) t).r = 0 := by rw [f]
  have s2 : (orb b Q (z+p^t) t).r = 0 := by rw [f']
  have fl := flip (v := (orb a P z t).v) (orb a P z t).m
  have fl' := flip (v := (orb b Q z t).v) (orb b Q z t).m
  rw [W_free (z := z) (t := t) (by omega)]
  have E1 := childP (ζ := z) h h'
  have E2 := childP (ζ := z+p^t) s1 s2
  have O1 := childD (ζ := z) h h'
  have O2 := childD (ζ := z+p^t) s1 s2
  have M1 := childM (ζ := z) h h'
  have M2 := childM (ζ := z+p^t) s1 s2
  have M1' := childM (ζ := z) h' h
  have M2' := childM (ζ := z+p^t) s2 s1
  rw [f, f'] at E2 O2 M2 M2'
  have w := W0_nn (orb a P z t) (orb b Q z t) p1 p2
  have w1 := mk_eta h; have w2 := mk_eta h'
  generalize hx : (orb a P z t).v = x at *; generalize hy : (orb b Q z t).v = y at *
  generalize (orb a P z t).m = m at *; generalize (orb b Q z t).m = m' at *
  generalize (orb a P z t).P = P' at *; generalize (orb b Q z t).P = Q' at *
  obtain ⟨n, rfl⟩ : ∃ n, m' = m+n := ⟨m'-m, by omega⟩
  have hG' : n = 0 → Fz.us ≤ P'+Q' := fun h => hG (by omega)
  have hs : y - 3^n*x = (y + 3^(m+n)*1) - 3^n*(x + 3^m*1) := by grind
  rw [w1, w2]
  have L : lv m (m+n) = n := by unfold lv; omega
  -- active case
  have active : Fz.F2 (lv (m+1) (m+n)) (lv m (m+n)) + (55/100*(7072/10000*(3*P'+1)) + 7072/10000*Q')*Fz.R (lv (m+1) (m+n))
     + (Fz.F2 (lv (m+n+1) m) (lv (m+n) m) + (55/100*(7072/10000*(3*Q'+1)) + 7072/10000*P')*Fz.R (lv (m+n+1) m))
     ≤ 2*W0 ⟨x,0,m,P'⟩ ⟨y,0,m+n,Q'⟩ := by
    rw [W0_free, lv_sym (m+n) m, L]
    have c := clk_nn ⟨x,0,m,P'⟩ ⟨y,0,m+n,Q'⟩
    cases n with
    | zero =>
      rw [show lv (m+1) (m+0) = 1 by unfold lv; omega, show lv (m+0+1) m = 1 by unfold lv; omega]
      have := Fz.att0 P' Q' p1 p2 (hG' rfl); grind
    | succ n =>
      rw [show lv (m+1) (m+(n+1)) = n by unfold lv; omega, show lv (m+(n+1)+1) m = n+2 by unfold lv; omega]
      have := Fz.att n P' Q' p1 p2; grind
  by_cases hv : Even x <;> by_cases hv' : Even y
  · have nx : ¬ Even (x + 3^m*1) := fun h => fl.1 h hv
    have ny : ¬ Even (y + 3^(m+n)*1) := fun h => fl'.1 h hv'
    have k := (sameParity x y _ _ m n P' Q' p1 p2 hv hv' nx hs hG').1
    rw [E1 hv hv', O2 nx ny]; exact k
  · have nx : ¬ Even (x + 3^m*1) := fun h => fl.1 h hv
    have ny : Even (y + 3^(m+n)*1) := fl'.2 hv'
    rw [W_sym a P b Q (t+1) z, M1' hv' hv, M2 nx ny]; grind
  · have nx : Even (x + 3^m*1) := fl.2 hv
    have ny : ¬ Even (y + 3^(m+n)*1) := fun h => fl'.1 h hv'
    rw [M1 hv hv', W_sym a P b Q (t+1) (z+p^t), M2' ny nx]; exact active
  · have nx : Even (x + 3^m*1) := fl.2 hv
    have ny : Even (y + 3^(m+n)*1) := fl'.2 hv'
    have k := sameParity _ _ x y m n P' Q' p1 p2 nx ny hv hs.symm hG'
    rw [O1 hv hv', E2 nx ny]
    have k1 := k.1
    rw [W0_free (x+3^m*1), k.2, ← W0_free] at k1; rw [Rat.add_comm]; exact k1

/-- good state: both free, same level, series below the threshold -/
def Good (a : G) (P : Rat) (b : G) (Q : Rat) (t : Nat) (z : G) : Prop :=
  (orb a P z t).r = 0 ∧ (orb b Q z t).r = 0 ∧ (orb a P z t).m = (orb b Q z t).m ∧
    (orb a P z t).P + (orb b Q z t).P < Fz.us
/-- **W does not increase on average outside the good states** -/
theorem W_sup {a b : G} {P Q : Rat} {t : Nat} {z : G} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : ¬ Good a P b Q t z) :
    W a P b Q (t+1) z + W a P b Q (t+1) (z+p^t) ≤ 2*W a P b Q t z := by
  have r1 := orb_r2 a P z t; have r2 := orb_r2 b Q z t
  have c1 : (orb a P z t).r = 0 ∨ (orb a P z t).r = 1 ∨ (orb a P z t).r = 2 := by omega
  have c2 : (orb b Q z t).r = 0 ∨ (orb b Q z t).r = 1 ∨ (orb b Q z t).r = 2 := by omega
  have sy := W_sym a P b Q
  rcases c1 with h | h | h <;> rcases c2 with h' | h' | h'
  · have hB' : (orb a P z t).m = (orb b Q z t).m → Fz.us ≤ (orb a P z t).P + (orb b Q z t).P := by
      intro hm; have := fun k => hB ⟨h, h', hm, k⟩; grind
    by_cases hm : (orb a P z t).m ≤ (orb b Q z t).m
    · exact sup00 hP hQ h h' hm hB'
    · rw [sy, sy, sy]; exact sup00 hQ hP h' h (by omega) (fun k => by omega)
  · rw [sy, sy, sy]; exact sup10 hQ hP h' h
  · rw [sy, sy, sy]; exact sup20 hQ hP h' h
  · exact sup10 hP hQ h h'
  · rw [sup11 h h']; exact Rat.le_refl
  · exact sup12 hP hQ h h'
  · exact sup20 hP hQ h h'
  · rw [sy, sy, sy]; exact sup12 hQ hP h' h
  · rw [sup22 h h']; exact Rat.le_refl
end G

namespace G
open Classical
/-! ### Size of the gaps (Theorem 9) -/
/-- |a|² ≤ w r² -/
def LeW (w : Rat) (a : G) (r : Rat) : Prop := ((nsq a : Int) : Rat) ≤ w*(r*r)
theorem LeW.add {w : Rat} (hw : 0 ≤ w) {a b : G} {r s : Rat} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : LeW w a r) (h2 : LeW w b s) : LeW w (a+b) (r+s) := by
  unfold LeW at *
  have e1 : ((nsq a:Int):Rat) = (a.re:Rat)*a.re + (a.im:Rat)*a.im := by simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  have e2 : ((nsq b:Int):Rat) = (b.re:Rat)*b.re + (b.im:Rat)*b.im := by simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  have e3 : ((nsq (a+b):Int):Rat) = ((a.re:Rat)+b.re)*((a.re:Rat)+b.re) + ((a.im:Rat)+b.im)*((a.im:Rat)+b.im) := by
    simp [nsq, Rat.intCast_add, Rat.intCast_mul]
  rw [e3]; rw [e1] at h1; rw [e2] at h2
  generalize (a.re:Rat) = x at *; generalize (a.im:Rat) = y at *
  generalize (b.re:Rat) = z at *; generalize (b.im:Rat) = v at *
  have key : x*z + y*v ≤ w*(r*s) := by
    apply sq_le (Rat.mul_nonneg hw (Rat.mul_nonneg hr hs))
    have h3 := sq_nn (x*v - y*z)
    have h4 := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ z*z+v*v by have := sq_nn z; have := sq_nn v; grind)
    have h5 := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ w*(r*r) from Rat.mul_nonneg hw (sq_nn r))
    grind
  grind
def w2 : Nat → Rat
  | 0 => 1
  | n+1 => 2 * w2 n
theorem w2_pos (n : Nat) : 0 < w2 n := by
  induction n with
  | zero => simp only [w2]; grind
  | succ n ih => simp only [w2]; grind
theorem w2_cast (k : Nat) : w2 k = ((2^k:Nat):Rat) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [w2]; rw [ih, Nat.pow_succ, Rat.natCast_mul]; grind
theorem nsq_pn (n : Nat) : ((nsq (p^n) : Int):Rat) = w2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show p^(n+1) = p^n*p from rfl, nsqR_mul, ih, show nsq p = 2 by decide]; simp only [w2]; grind
/-- size of an orbit -/
def Gr (z : G) (t : Nat) (o : Orb) : Prop := ∃ (t' m' : Nat) (P' : Rat) (A : G), 0 ≤ P' ∧ p^t'*o.v = 3^m'*z + A ∧ LeW (w2 t') A P' ∧
   ((o.r = 0 ∧ t = t' ∧ o.m = m' ∧ o.P = P') ∨ (o.r = 1 ∧ ¬ Even o.v ∧ t = t'+2 ∧ o.m = m'+1 ∧ o.P = κ*(κ*(3*P'+1))) ∨
    (o.r = 2 ∧ ¬ Even o.v ∧ t = t'+1 ∧ o.m = m'+1 ∧ o.P = κ*(3*P'+1)))
theorem Gr.stp {z : G} {t : Nat} {o : Orb} (h : Gr z t o) : Gr z (t+1) (stp o) := by
  obtain ⟨v, r, m, P⟩ := o
  obtain ⟨t', m', P', A, h0, h1, h2, h3⟩ := h
  have hw := w2_pos t'
  simp only at h1 h3
  rcases h3 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, ho, rfl, rfl, rfl⟩ | ⟨rfl, ho, rfl, rfl, rfl⟩
  · by_cases hv : Even v
    · refine ⟨t+1, m, κ*P, A, by unfold κ; grind, ?_, ?_, .inl (by simp [G.stp, hv])⟩
      · obtain ⟨s, rfl⟩ := (even_iff v).1 hv
        simp only [G.stp, hv, if_true, dim_p]; rw [← h1]; grind
      · unfold LeW κ at *; simp only [w2]
        have := Rat.mul_nonneg (Rat.le_of_lt hw) (sq_nn P); grind
    · exact ⟨t, m, P, A, h0, by simp [G.stp, hv, h1], h2, .inr (.inr (by simp [G.stp, hv]))⟩
  · refine ⟨t'+3, m'+1, κ*(κ*(κ*(3*P'+1))), 3*A + p^t'*u v, by unfold κ; grind, ?_, ?_, .inl (by simp [G.stp])⟩
    · simp only [G.stp, if_true]
      have := half3_spec ho
      simp; rw [show p^(t'+3)*half3 v = p^t'*(p^3*half3 v) by grind, this,
        show p^t'*(3*v + u v) = 3*(p^t'*v) + p^t'*u v by grind, h1]; grind
    · have a1 : LeW (w2 t') (3*A) (3*P') := by
        unfold LeW at *; rw [nsqR_mul, show nsq 3 = 9 by decide]; grind
      have a2 : LeW (w2 t') (p^t'*u v) 1 := by
        unfold LeW; rw [nsqR_mul, nsq_pn]
        have : nsq (u v) = 1 := by rcases u_isU v with h|h|h|h <;> rw [h] <;> decide
        rw [this]; grind
      have a3 := LeW.add (Rat.le_of_lt hw) (by grind) (by grind) a1 a2
      unfold LeW κ at *; simp only [w2]
      have := Rat.mul_nonneg (Rat.le_of_lt hw) (sq_nn (3*P'+1)); grind
  · exact ⟨t', m', P', A, h0, by simp [G.stp, h1], h2, .inr (.inl (by simp [G.stp, ho]))⟩
theorem orb_Gr (a : G) (P : Rat) (hP : 0 ≤ P) (ha : LeW 1 a P) (z : G) (t : Nat) : Gr z t (orb a P z t) := by
  induction t with
  | zero => exact ⟨0, 0, P, a, hP, by simp only [orb]; grind, ha, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | succ t ih => exact ih.stp

/-! ### From bounded states merging is reached (uses Theorem 7) -/
/-- the same thing in division time, for two starting points z+a, z+b -/
def FuV (N : Nat) (a b z : G) : Prop := Vn N (z+a) = Vn N (z+b) ∧ od N (z+a) = od N (z+b)
/-- z and z+d coincide after n steps of T, with the same number of divisions -/
def FuT (n : Nat) (d z : G) : Prop := Tn n z = Tn n (z+d) ∧ dv n z = dv n (z+d)
theorem FuV.merged {N : Nat} {d z : G} (h : FuV N 0 d z) : FuT (N + od N z) d z := by
  obtain ⟨h1, h2⟩ := h
  rw [show z + 0 = z by grind] at h1 h2
  have a := Vn_Tn N z; have b := Vn_Tn N (z+d)
  exact ⟨by rw [← a.1, h1, b.1, h2], by rw [a.2, h2, b.2]⟩
theorem natR (x : Rat) : ∃ n : Nat, x ≤ (n:Rat) := Tree.arch x

theorem free_ordered (M : Nat) : ∃ K : Nat, ∀ (a b : G) (P Q : Rat) (t : Nat) (z : G), 0 ≤ P → 0 ≤ Q → LeW 1 a P → LeW 1 b Q →
    (orb a P z t).r = 0 → (orb b Q z t).r = 0 → (orb a P z t).m ≤ (orb b Q z t).m →
    lv (orb a P z t).m (orb b Q z t).m ≤ M → (orb a P z t).P ≤ (M:Rat) → (orb b Q z t).P ≤ (M:Rat) →
    ∃ K', K' ≤ K ∧ ∃ x : G, ∃ N, ∀ s : G, FuV N a b (z + p^t*(x + p^K'*s)) := by
  let C : Nat := (M + 3^M*M)*(M + 3^M*M)
  let B : Nat := C + 9^M
  refine ⟨162 + 10*B + (M+3)*(B+21), ?_⟩
  intro a b P Q t z hP hQ ha hb h h' hm hn hPM hQM
  obtain ⟨n, hn'⟩ : ∃ n, (orb b Q z t).m = (orb a P z t).m + n := ⟨(orb b Q z t).m - (orb a P z t).m, by omega⟩
  have hnM : n ≤ M := by unfold lv at hn; omega
  have g1 := orb_Gr a P hP ha z t; have g2 := orb_Gr b Q hQ hb z t
  obtain ⟨t1, m1, P1, A1, p0, p1, p2, p3⟩ := g1
  obtain ⟨t2, m2, P2, A2, q0, q1, q2, q3⟩ := g2
  obtain ⟨_, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    rcases p3 with h1 | h1 | h1
    · exact h1
    · omega
    · omega
  obtain ⟨_, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    rcases q3 with h1 | h1 | h1
    · exact h1
    · omega
    · omega
  generalize hx : (orb a P z t).v = x at *; generalize hy : (orb b Q z t).v = y at *
  -- size of the gap
  have h3n : (3:G)^n = R (3^n) := R3 n
  have hc : nn (y - 3^n*x) ≤ 2^B := by
    have e : p^t*(y - 3^n*x) = A2 + (-(3^n))*A1 := by
      have : p^t*(y - 3^n*x) = p^t*y - 3^n*(p^t*x) := by grind
      rw [this, p1, q1, hn']; grind
    have hw := w2_pos t
    have b1 : LeW (w2 t) ((-(3^n))*A1) (((3^M:Nat):Rat)*(orb a P z t).P) := by
      unfold LeW at *; rw [nsqR_mul]
      have : nsq (-((3:G)^n)) = ((3^n*3^n : Nat):Int) := by rw [h3n]; simp [nsq, R, Int.neg_mul_neg]
      rw [this]
      have l1 : 3^n ≤ 3^M := Nat.pow_le_pow_right (by omega) hnM
      have l2 : 3^n*3^n ≤ 3^M*3^M := Nat.mul_le_mul l1 l1
      have l3 : (((3^n*3^n:Nat):Int):Rat) ≤ ((3^M:Nat):Rat)*((3^M:Nat):Rat) := by
        rw [← Rat.natCast_mul]; exact_mod_cast l2
      have l4 : (0:Rat) ≤ (((3^n*3^n:Nat):Int):Rat) := by exact_mod_cast Nat.zero_le _
      have k1 := Rat.mul_le_mul_of_nonneg_left p2 l4
      have k2 := Rat.mul_le_mul_of_nonneg_right l3 (show 0 ≤ w2 t*((orb a P z t).P*(orb a P z t).P) from Rat.mul_nonneg (Rat.le_of_lt hw) (sq_nn _))
      grind
    have s0 : (0:Rat) ≤ ((3^M:Nat):Rat) := by exact_mod_cast Nat.zero_le _
    have b2 := LeW.add (Rat.le_of_lt hw) q0 (Rat.mul_nonneg s0 p0) q2 b1
    rw [← e] at b2
    unfold LeW at b2; rw [nsqR_mul, nsq_pn] at b2
    have b3 := Rat.le_of_mul_le_mul_left b2 hw
    have b4 : (orb b Q z t).P + ((3^M:Nat):Rat)*(orb a P z t).P ≤ ((M + 3^M*M : Nat):Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left hPM s0
      rw [Rat.natCast_add, Rat.natCast_mul]; grind
    have b5 : 0 ≤ (orb b Q z t).P + ((3^M:Nat):Rat)*(orb a P z t).P := by
      have := Rat.mul_nonneg s0 p0; grind
    have b6 : ((nsq (y - 3^n*x):Int):Rat) ≤ ((C:Nat):Rat) := by
      show _ ≤ (((M + 3^M*M)*(M + 3^M*M) : Nat):Rat)
      rw [Rat.natCast_mul]
      have k1 := Rat.mul_le_mul_of_nonneg_left b4 b5
      have k2 := Rat.mul_le_mul_of_nonneg_right b4 (show (0:Rat) ≤ ((M + 3^M*M : Nat):Rat) by grind)
      grind
    rw [← nn_cast] at b6
    have b7 : nn (y - 3^n*x) ≤ C := by exact_mod_cast b6
    have : B < 2^B := Nat.lt_two_pow_self
    have : C ≤ B := Nat.le_add_right _ _
    omega
  have hk : 9^n ≤ 2^B := by
    have l1 : 9^n ≤ 9^M := Nat.pow_le_pow_right (by omega) hnM
    have : B < 2^B := Nat.lt_two_pow_self
    have : 9^M ≤ B := Nat.le_add_left _ _
    omega
  obtain ⟨K, r', _, _, hK, _, N, hN⟩ := theorem7b n B (y - 3^n*x) hk hc 0 (by omega) 0
  refine ⟨K, Nat.le_trans hK (by have := Nat.mul_le_mul_right (B+21) (show n+3 ≤ M+3 by omega); omega), ?_⟩
  obtain ⟨i, s0, hi⟩ := inv3q (orb a P z t).m K
  refine ⟨i*(r' - x), t+N, fun s => ?_⟩
  have f1 := orb_free h (i*(r' - x) + p^K*s); have f2 := orb_free h' (i*(r' - x) + p^K*s)
  rw [hx] at f1; rw [hy] at f2
  have true_value : ∀ (a : G) (P : Rat) (ζ : G) (v : G) (m : Nat) (P' : Rat), orb a P ζ t = ⟨v,0,m,P'⟩ → Vn t (ζ+a) = v ∧ od t (ζ+a) = m := by
    intro a P ζ v m P' ho
    obtain ⟨t', m', h1, h2, h3⟩ := orb_V a P ζ t
    rw [ho] at h1 h3
    rcases h3 with ⟨_, rfl, rfl⟩ | h3 | h3
    · exact ⟨h1, h2⟩
    · simp at h3
    · simp at h3
  have v1 := true_value _ _ _ _ _ _ f1; have v2 := true_value _ _ _ _ _ _ f2
  have e1 : x + 3^(orb a P z t).m*(i*(r' - x) + p^K*s) = r' + p^K*(s0*(r'-x) + 3^(orb a P z t).m*s) := by
    have : x + 3^(orb a P z t).m*(i*(r' - x) + p^K*s) = x + (3^(orb a P z t).m*i)*(r'-x) + p^K*(3^(orb a P z t).m*s) := by grind
    rw [this, hi]; grind
  have e2 : y + 3^(orb b Q z t).m*(i*(r' - x) + p^K*s) =
      3^n*(x + 3^(orb a P z t).m*(i*(r' - x) + p^K*s)) + (y - 3^n*x) := by rw [hn']; grind
  rw [e2, e1] at v2; rw [e1] at v1
  obtain ⟨n1, n2⟩ := hN (s0*(r'-x) + 3^(orb a P z t).m*s)
  refine ⟨?_, ?_⟩
  · rw [Vn_add, Vn_add, v1.1, v2.1, n1]
  · rw [od_add, od_add, v1.1, v2.1, v1.2, v2.2, n2, hn']; omega

/-- nodes of the digit tree: t digits read, z their sum -/
def f0 (s : Nat × G) : Nat × G := (s.1+1, s.2)
def f1 (s : Nat × G) : Nat × G := (s.1+1, s.2 + p^s.1)
/-- the whole class z mod π^t merges -/
def Fu (d : G) (s : Nat × G) : Prop := ∃ N, ∀ x, FuV N 0 d (s.2 + p^s.1*x)
theorem Fu_ass (d : G) (s : Nat × G) (h : Fu d s) : Fu d (f0 s) ∧ Fu d (f1 s) := by
  obtain ⟨N, h⟩ := h
  constructor <;> refine ⟨N, fun x => ?_⟩
  · have := h (p*x); simp only [f0]; rwa [show s.2 + p^s.1*(p*x) = s.2 + p^(s.1+1)*x by grind] at this
  · have := h (1+p*x); simp only [f1]; rwa [show s.2 + p^s.1*(1+p*x) = s.2 + p^s.1 + p^(s.1+1)*x by grind] at this
theorem arrives (d : G) (K : Nat) (t : Nat) (z x : G) (h : ∃ N, ∀ s, FuV N 0 d (z + p^t*(x + p^K*s))) :
    Tree.Arr f0 f1 (Fu d) K (t, z) := by
  obtain ⟨N, h⟩ := h
  induction K generalizing t z x with
  | zero => refine ⟨N, fun s => ?_⟩; have := h (s - x); rwa [show z + p^t*(x + p^0*(s-x)) = z + p^t*s by grind] at this
  | succ K ih =>
    by_cases hx : Even x
    · obtain ⟨y, rfl⟩ := (even_iff x).1 hx
      left; apply ih (t+1) z y; intro s; have := h s
      rwa [show z + p^t*(p*y + p^(K+1)*s) = z + p^(t+1)*(y + p^K*s) by grind] at this
    · have : Even (x - 1) := by unfold Even at *; simp; omega
      obtain ⟨y, hy⟩ := (even_iff _).1 this
      right; apply ih (t+1) (z + p^t) y; intro s; have := h s
      rwa [show z + p^t*(x + p^(K+1)*s) = z + p^t + p^(t+1)*(y + p^K*s) by
        rw [show x = p*y + 1 by rw [← hy]; grind]; grind] at this

/-- W for the pair z, z+d -/
noncomputable def Wd (d : G) (s : Nat × G) : Rat := W 0 0 d (nn d : Rat) s.1 s.2
theorem Q0 (d : G) : (0:Rat) ≤ (nn d : Rat) := by exact_mod_cast Nat.zero_le _
theorem Qd (d : G) : LeW 1 d (nn d : Rat) := by
  unfold LeW; rw [← nn_cast]
  have : nn d ≤ nn d * nn d := by
    rcases Nat.eq_zero_or_pos (nn d) with h | h
    · rw [h]; omega
    · exact Nat.le_mul_of_pos_left _ h
  have h2 : ((nn d:Nat):Rat) ≤ ((nn d * nn d:Nat):Rat) := by exact_mod_cast this
  rw [Rat.natCast_mul] at h2
  have : (((nn d:Nat):Int):Rat) = ((nn d:Nat):Rat) := rfl
  rw [this]; grind
theorem P00 : LeW 1 0 0 := by unfold LeW; rw [show nsq 0 = 0 by decide]; grind
theorem W0_pos (o o' : Orb) (h : 0 ≤ o.P) (h' : 0 ≤ o'.P) : 0 ≤ W0 o o' := by
  have h1 := W0_nn o o' h h'
  have h2 := Fz.R_pos (lv o.m o'.m)
  have : ∀ r, 0 ≤ wt r := by intro r; unfold wt; (repeat' split) <;> grind
  have h3 := Rat.mul_nonneg (this o.r) h; have h4 := Rat.mul_nonneg (this o'.r) h'
  have := Rat.mul_nonneg (show 0 ≤ wt o.r*o.P + wt o'.r*o'.P by grind) (Rat.le_of_lt h2.1)
  grind
theorem Wd_nn (d : G) (s : Nat × G) : 0 ≤ Wd d s := by
  have := fun z t => W0_pos (orb 0 0 z t) (orb d (nn d) z t) (orb_P _ _ (by grind) _ _) (orb_P _ _ (Q0 d) _ _)
  unfold Wd W
  split
  · have a := this s.2 (s.1+1); have b := this (s.2+p^s.1) (s.1+1); grind
  · split
    · have a := this s.2 (s.1+2); have b := this (s.2+p^(s.1+1)) (s.1+2)
      have c := this (s.2+p^s.1) (s.1+2); have e := this (s.2+p^s.1+p^(s.1+1)) (s.1+2); grind
    · exact this _ _
def B0 (d : G) (s : Nat × G) : Prop := Good 0 0 d (nn d : Rat) s.1 s.2
theorem Wd_sup (d : G) (s : Nat × G) (h : ¬ B0 d s) : Wd d (f0 s) + Wd d (f1 s) ≤ 2*Wd d s :=
  W_sup (by grind) (Q0 d) h

/-- free states with W ≤ L -/
theorem rag0 (d : G) (L : Rat) : ∃ K, ∀ s : Nat × G, (orb 0 0 s.2 s.1).r = 0 → (orb d (nn d) s.2 s.1).r = 0 →
    Wd d s ≤ L → Tree.Arr f0 f1 (Fu d) K s := by
  obtain ⟨M0, hM0⟩ := natR L
  -- (P+Q) R(n) ≤ L with n ≤ M0
  have Rm : ∀ n m, n ≤ m → Fz.R m ≤ Fz.R n := by
    intro n m h; induction h with
    | refl => exact Rat.le_refl
    | step _ ih => simp only [Fz.R]; have := Fz.R_pos ‹Nat›; grind
  have hR := Fz.R_pos M0
  obtain ⟨M1, hM1⟩ := natR (L/Fz.R M0)
  obtain ⟨K, hK⟩ := free_ordered (M0+M1)
  refine ⟨K, fun s h h' hW => ?_⟩
  obtain ⟨t, z⟩ := s
  simp only at h h'
  unfold Wd at hW; simp only at hW
  rw [W_free (.inl h), mk_eta h, mk_eta h', W0_free] at hW
  have p1 := orb_P 0 0 (by grind) z t; have p2 := orb_P d _ (Q0 d) z t
  have c := clk_nn ⟨(orb 0 0 z t).v,0,(orb 0 0 z t).m,(orb 0 0 z t).P⟩ ⟨(orb d (nn d) z t).v,0,(orb d (nn d) z t).m,(orb d (nn d) z t).P⟩
  have g := Fz.gg_ge (lv (orb 0 0 z t).m (orb d (nn d) z t).m)
  have g' := Fz.gg_nn (lv (orb 0 0 z t).m (orb d (nn d) z t).m)
  have r := Fz.R_pos (lv (orb 0 0 z t).m (orb d (nn d) z t).m)
  have q := Rat.mul_nonneg (show 0 ≤ (orb 0 0 z t).P + (orb d (nn d) z t).P by grind) (Rat.le_of_lt r.1)
  have n1 : lv (orb 0 0 z t).m (orb d (nn d) z t).m ≤ M0 := by
    have : ((lv (orb 0 0 z t).m (orb d (nn d) z t).m : Nat):Rat) ≤ ((M0:Nat):Rat) := by grind
    exact_mod_cast this
  have q2 : (orb 0 0 z t).P + (orb d (nn d) z t).P ≤ ((M0+M1:Nat):Rat) := by
    have k1 := Rat.mul_le_mul_of_nonneg_left (Rm _ _ n1) (show 0 ≤ (orb 0 0 z t).P + (orb d (nn d) z t).P by grind)
    have k2 : ((orb 0 0 z t).P + (orb d (nn d) z t).P)*Fz.R M0 ≤ (L/Fz.R M0)*Fz.R M0 := by
      rw [Rat.div_mul_cancel (by grind)]; grind
    have k3 := Rat.le_of_mul_le_mul_right k2 hR.1
    have : (0:Rat) ≤ (M0:Rat) := by exact_mod_cast Nat.zero_le _
    rw [Rat.natCast_add]; grind
  have fin : ∃ K', K' ≤ K ∧ ∃ x : G, ∃ N, ∀ s : G, FuV N 0 d (z + p^t*(x + p^K'*s)) := by
    by_cases hm : (orb 0 0 z t).m ≤ (orb d (nn d) z t).m
    · exact hK 0 d 0 _ t z (by grind) (Q0 d) P00 (Qd d) h h' hm (by omega) (by grind) (by grind)
    · obtain ⟨K', h1, x, N, h2⟩ := hK d 0 _ 0 t z (Q0 d) (by grind) (Qd d) P00 h' h (by omega) (by rw [lv_sym]; omega) (by grind) (by grind)
      exact ⟨K', h1, x, N, fun s => ⟨(h2 s).1.symm, (h2 s).2.symm⟩⟩
  obtain ⟨K', h1, x, N, h2⟩ := fin
  exact Tree.Arr_mono (Fu_ass d) h1 _ (arrives d K' t z x ⟨N, h2⟩)

theorem Wd_f (d : G) (s : Nat × G) (L : Rat) (h : ¬ B0 d s) (hW : Wd d s ≤ L) : Wd d (f0 s) ≤ 2*L ∧ Wd d (f1 s) ≤ 2*L := by
  have := Wd_sup d s h; have := Wd_nn d (f0 s); have := Wd_nn d (f1 s); grind

theorem rag (d : G) (L : Rat) : ∃ K, ∀ s : Nat × G, Wd d s ≤ L → Tree.Arr f0 f1 (Fu d) K s := by
  obtain ⟨K0, h0⟩ := rag0 d L
  obtain ⟨K1, h1⟩ := rag0 d (2*L)
  obtain ⟨K2, h2⟩ := rag0 d (2*(2*L))
  have mono := fun {n m : Nat} (h : n ≤ m) s => Tree.Arr_mono (Fu_ass d) h s
  -- first group: at most one pending division
  have A : ∀ L' K', (∀ s : Nat × G, (orb 0 0 s.2 s.1).r = 0 → (orb d (nn d) s.2 s.1).r = 0 → Wd d s ≤ 2*L' → Tree.Arr f0 f1 (Fu d) K' s) →
      ∀ s : Nat × G, (orb 0 0 s.2 s.1).r ≤ 1 → (orb d (nn d) s.2 s.1).r ≤ 1 →
        ((orb 0 0 s.2 s.1).r = 1 ∨ (orb d (nn d) s.2 s.1).r = 1) → Wd d s ≤ L' → Tree.Arr f0 f1 (Fu d) (K'+1) s := by
    intro L' K' H s r1 r2 r3 hW
    obtain ⟨w1, w2⟩ := Wd_f d s L' (by unfold B0 Good; omega) hW
    obtain ⟨t, z⟩ := s
    simp only at r1 r2 r3
    have e : z + p^t = z + p^t*1 := by grind
    by_cases c1 : (orb 0 0 z t).r = 0
    · have c2 : (orb d (nn d) z t).r = 1 := by omega
      have f := orb_free c1 1; rw [← e] at f
      have g := orb_rmP d (nn d) z t 1; rw [← e] at g
      by_cases hv : Even (orb 0 0 z t).v
      · left; exact H _ (by simp [f0, orb, stp, c1, hv]) (by simp [f0, orb, stp, c2]) w1
      · right; exact H _ (by simp only [f1, orb, f, stp, (flip _).2 hv]; simp) (by simp [f1, orb, stp, g.1, c2]) w2
    · have c1' : (orb 0 0 z t).r = 1 := by omega
      by_cases c2 : (orb d (nn d) z t).r = 0
      · have f := orb_free c2 1; rw [← e] at f
        have g := orb_rmP 0 0 z t 1; rw [← e] at g
        by_cases hv : Even (orb d (nn d) z t).v
        · left; exact H _ (by simp [f0, orb, stp, c1']) (by simp [f0, orb, stp, c2, hv]) w1
        · right; exact H _ (by simp [f1, orb, stp, g.1, c1']) (by simp only [f1, orb, f, stp, (flip _).2 hv]; simp) w2
      · have c2' : (orb d (nn d) z t).r = 1 := by omega
        left; exact H _ (by simp [f0, orb, stp, c1']) (by simp [f0, orb, stp, c2']) w1
  refine ⟨K0+K1+K2+2, fun s hW => ?_⟩
  have r1 := orb_r2 0 0 s.2 s.1; have r2 := orb_r2 d (nn d) s.2 s.1
  by_cases c : (orb 0 0 s.2 s.1).r ≤ 1 ∧ (orb d (nn d) s.2 s.1).r ≤ 1
  · by_cases c' : (orb 0 0 s.2 s.1).r = 0 ∧ (orb d (nn d) s.2 s.1).r = 0
    · exact mono (by omega) s (h0 s c'.1 c'.2 hW)
    · exact mono (by omega) s (A L K1 h1 s c.1 c.2 (by omega) hW)
  · obtain ⟨w1, w2⟩ := Wd_f d s L (by unfold B0 Good; omega) hW
    obtain ⟨t, z⟩ := s
    simp only at r1 r2 c
    have e : z + p^t = z + p^t*1 := by grind
    -- after a suitable step we are left with at most one pending division
    have key : ∀ (a : G) (P : Rat), (orb a P z t).r ≠ 0 → (orb a P z (t+1)).r = (orb a P z t).r - 1 ∧ 
        (orb a P (z+p^t) (t+1)).r = (orb a P z t).r - 1 := by
      intro a P h
      have g := orb_rmP a P z t 1; rw [← e] at g
      have := orb_r2 a P z t
      have : (orb a P z t).r = 1 ∨ (orb a P z t).r = 2 := by omega
      rcases this with h | h <;> simp [orb, stp, g.1, h]
    have key0 : ∀ (a : G) (P : Rat), (orb a P z t).r = 0 → (orb a P z (t+1)).r = 0 ∨ (orb a P (z+p^t) (t+1)).r = 0 := by
      intro a P h
      have f := orb_free h 1; rw [← e] at f
      by_cases hv : Even (orb a P z t).v
      · left; simp [orb, stp, h, hv]
      · right; simp only [orb, f, stp, (flip _).2 hv]; simp
    have fin : ∀ s : Nat × G, (orb 0 0 s.2 s.1).r ≤ 1 → (orb d (nn d) s.2 s.1).r ≤ 1 →
        ((orb 0 0 s.2 s.1).r = 1 ∨ (orb d (nn d) s.2 s.1).r = 1) → Wd d s ≤ 2*L → Tree.Arr f0 f1 (Fu d) (K0+K1+K2+1) s :=
      fun s a b c hW => mono (by omega) s (A (2*L) K2 h2 s a b c hW)
    by_cases c1 : (orb 0 0 z t).r = 0
    · have k := key d (nn d) (by omega)
      rcases key0 0 0 c1 with h | h
      · left; exact fin _ (by simp only [f0]; omega) (by simp only [f0]; omega) (by simp only [f0]; omega) w1
      · right; exact fin _ (by simp only [f1]; omega) (by simp only [f1]; omega) (by simp only [f1]; omega) w2
    · have k := key 0 0 c1
      by_cases c2 : (orb d (nn d) z t).r = 0
      · rcases key0 d (nn d) c2 with h | h
        · left; exact fin _ (by simp only [f0]; omega) (by simp only [f0]; omega) (by simp only [f0]; omega) w1
        · right; exact fin _ (by simp only [f1]; omega) (by simp only [f1]; omega) (by simp only [f1]; omega) w2
      · have k' := key d (nn d) c2
        left; exact fin _ (by simp only [f0]; omega) (by simp only [f0]; omega) (by simp only [f0]; omega) w1

theorem good_W (d : G) (s : Nat × G) (h : B0 d s) : Wd d s ≤ Fz.us + Fz.gg 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Wd; rw [W_free (.inl h1), mk_eta h1, mk_eta h2, W0_free, h3, clk_0]
  have : lv (orb d (nn d) s.2 s.1).m (orb d (nn d) s.2 s.1).m = 0 := by unfold lv; omega
  rw [this]; simp only [Fz.R]; grind

theorem proportion (d : G) (e : Rat) (he : 0 < e) : ∃ N, ∀ n, N ≤ n → Tree.q f0 f1 (Fu d) n (0, 0) ≤ e :=
  Tree.merging_certain (Fu_ass d) (Wd d) (Wd_nn d) (Go := B0 d) (fun s _ h => Wd_sup d s h) (rag d) _ (good_W d) _ e he

/-! from merging in division time to merging with the same number of steps on the whole class -/
theorem od_m (P : Rat) (z : G) (t : Nat) : od t (z+0) = (orb 0 P z t).m := by
  obtain ⟨t', m', h1, h2, h3⟩ := orb_V 0 P z t
  have o1 : ∀ v : G, ¬ Even v → od 1 v = 1 ∧ od 2 v = 1 := by
    intro v h
    obtain ⟨s, hs⟩ := odd_form v h
    have hV := V_odd s (u_isU v); rw [← hs] at hV
    have : Even (V v) := by rw [hV]; exact (even_iff _).2 ⟨p*(3*s - p*u v), by grind⟩
    simp [od, h, this]
  rcases h3 with ⟨_, rfl, h⟩ | ⟨_, rfl, h, k⟩ | ⟨_, rfl, h, k⟩
  · rw [h2, h]
  · rw [od_add, h1, (o1 _ k).2, h2, h]
  · rw [od_add, h1, (o1 _ k).1, h2, h]
theorem od_loc (N T : Nat) (h : N ≤ T) (z x : G) : od N (z + p^T*x) = od N z := by
  obtain ⟨j, rfl⟩ : ∃ j, T = N+j := ⟨T-N, by omega⟩
  have a := od_m 0 (z + p^N*(p^j*x)) N; have b := od_m 0 z N
  rw [(orb_rmP 0 0 z N _).2.1, ← b] at a
  rw [show z + p^(N+j)*x = z + p^N*(p^j*x) + 0 by grind, a]; congr 1; grind
/-- the whole class merges, after the same number n of steps -/
def FuU (d : G) (s : Nat × G) : Prop := ∃ n, ∀ x, FuT n d (s.2 + p^s.1*x)
theorem FuU_ass (d : G) (s : Nat × G) (h : FuU d s) : FuU d (f0 s) ∧ FuU d (f1 s) := by
  obtain ⟨N, h⟩ := h
  constructor <;> refine ⟨N, fun x => ?_⟩
  · have := h (p*x); simp only [f0]; rwa [show s.2 + p^s.1*(p*x) = s.2 + p^(s.1+1)*x by grind] at this
  · have := h (1+p*x); simp only [f1]; rwa [show s.2 + p^s.1*(1+p*x) = s.2 + p^s.1 + p^(s.1+1)*x by grind] at this
theorem q_zero (d : G) (N : Nat) (m : Nat) (s : Nat × G) (hm : N ≤ s.1 + m) (h : ∀ x, FuV N 0 d (s.2 + p^s.1*x)) :
    Tree.q f0 f1 (FuU d) m s = 0 := by
  induction m generalizing s with
  | zero =>
    have : FuU d s := ⟨N + od N s.2, fun x => by
      have := (h x).merged; rwa [od_loc N s.1 (by omega)] at this⟩
    simp [Tree.q, this]
  | succ m ih =>
    have a := ih (f0 s) (by simp only [f0]; omega) (fun x => by
      have := h (p*x); simp only [f0]; rwa [show s.2 + p^s.1*(p*x) = s.2 + p^(s.1+1)*x by grind] at this)
    have b := ih (f1 s) (by simp only [f1]; omega) (fun x => by
      have := h (1+p*x); simp only [f1]; rwa [show s.2 + p^s.1*(1+p*x) = s.2 + p^s.1 + p^(s.1+1)*x by grind] at this)
    simp only [Tree.q, a, b]; grind
theorem q_unif (d : G) (n : Nat) (s : Nat × G) : ∃ N, ∀ m, N ≤ m → Tree.q f0 f1 (FuU d) m s ≤ Tree.q f0 f1 (Fu d) n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : Fu d s
    · obtain ⟨N, h'⟩ := h
      exact ⟨N, fun m hm => by rw [q_zero d N m s (by omega) h']; exact (Tree.q_le 0 s).1⟩
    · exact ⟨0, fun m _ => by have := (Tree.q_le (f := f0) (g := f1) (Fu := FuU d) m s).2; simp only [Tree.q, h, if_false]; exact this⟩
  | succ n ih =>
    obtain ⟨N1, h1⟩ := ih (f0 s); obtain ⟨N2, h2⟩ := ih (f1 s)
    refine ⟨N1+N2+1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    have := h1 m (by omega); have := h2 m (by omega)
    simp only [Tree.q]; grind
theorem proportionU (d : G) (e : Rat) (he : 0 < e) : ∃ N, ∀ n, N ≤ n → Tree.q f0 f1 (FuU d) n (0, 0) ≤ e := by
  obtain ⟨n, hn⟩ := proportion d e he
  obtain ⟨N, hN⟩ := q_unif d n (0,0)
  exact ⟨N, fun m hm => Rat.le_trans (hN m hm) (hn n (Nat.le_refl _))⟩

/-! ### Final statement: counting classes -/
/-- z with t known digits: all the ways of adding n digits 0/1 -/
def digitsFrom : Nat → Nat → G → List G
  | 0, _, z => [z]
  | n+1, t, z => digitsFrom n (t+1) z ++ digitsFrom n (t+1) (z + p^t)
/-- the 2^k sums b₀ + b₁π + … + b_{k-1}π^(k-1) with digits 0 or 1: one representative for each class mod π^k -/
def classes (k : Nat) : List G := digitsFrom k 0 0
theorem digits_len (n t : Nat) (z : G) : (digitsFrom n t z).length = 2^n := by
  induction n generalizing t z with
  | zero => rfl
  | succ n ih => simp [digitsFrom, ih]; omega
theorem digits_below (n t : Nat) (z r : G) (h : r ∈ digitsFrom n t z) : ∃ s, r = z + p^t*s := by
  induction n generalizing t z with
  | zero => simp [digitsFrom] at h; exact ⟨0, by rw [h]; grind⟩
  | succ n ih =>
    simp only [digitsFrom, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨s, hs⟩ := ih _ _ h; exact ⟨p*s, by rw [hs]; grind⟩
    · obtain ⟨s, hs⟩ := ih _ _ h; exact ⟨1+p*s, by rw [hs]; grind⟩
theorem digits_all (n t : Nat) (z x : G) : ∃ r ∈ digitsFrom n t z, ∃ s, z + p^t*x = r + p^(t+n)*s := by
  induction n generalizing t z x with
  | zero => exact ⟨z, by simp [digitsFrom], x, rfl⟩
  | succ n ih =>
    by_cases hx : Even x
    · obtain ⟨y, rfl⟩ := (even_iff x).1 hx
      obtain ⟨r, h1, s, h2⟩ := ih (t+1) z y
      exact ⟨r, by simp [digitsFrom, h1], s, by rw [show t+(n+1) = t+1+n by omega, ← h2]; grind⟩
    · have : Even (x - 1) := by unfold Even at *; simp; omega
      obtain ⟨y, hy⟩ := (even_iff _).1 this
      obtain ⟨r, h1, s, h2⟩ := ih (t+1) (z+p^t) y
      exact ⟨r, by simp [digitsFrom, h1], s, by
        rw [show t+(n+1) = t+1+n by omega, ← h2, show x = p*y + 1 by rw [← hy]; grind]; grind⟩
theorem pn_cancel (n : Nat) {a b : G} (h : p^n*a = p^n*b) : a = b := by
  induction n with
  | zero => grind
  | succ n ih => apply ih; apply p_cancel; grind
theorem digits_distinct (n t : Nat) (z : G) :
    (digitsFrom n t z).Pairwise (fun r r' => ¬ ∃ s, r' = r + p^(t+n)*s) := by
  induction n generalizing t z with
  | zero => simp [digitsFrom]
  | succ n ih =>
    simp only [digitsFrom]; rw [List.pairwise_append, show t+(n+1) = t+1+n by omega]
    refine ⟨ih _ _, ih _ _, ?_⟩
    rintro r hr r' hr' ⟨s, hs⟩
    obtain ⟨a, ha⟩ := digits_below _ _ _ _ hr; obtain ⟨b, hb⟩ := digits_below _ _ _ _ hr'
    have h1 : p^t*(1 + p*b) = p^t*(p*(a + p^n*s)) := by
      have : z + p^t + p^(t+1)*b = z + p^(t+1)*a + p^(t+1+n)*s := by rw [← hb, hs, ha]
      grind
    have h2 := pn_cancel t h1
    have h3 := even_yes (a + p^n*s); rw [← h2] at h3
    exact isU_odd (e := 1) (t := b) (by decide) h3
/-- there are 2^k classes mod π^k, every z lies in one of them, and they are all different -/
theorem classes_ok (k : Nat) : (classes k).length = 2^k ∧ (∀ z, ∃ r ∈ classes k, ∃ s, z = r + p^k*s) ∧
    (classes k).Pairwise (fun r r' => ¬ ∃ s, r' = r + p^k*s) := by
  refine ⟨digits_len _ _ _, fun z => ?_, by have := digits_distinct k 0 0; rwa [Nat.zero_add] at this⟩
  obtain ⟨r, h, s, h2⟩ := digits_all k 0 0 z
  exact ⟨r, h, s, by rw [Nat.zero_add] at h2; rw [← h2]; grind⟩
/-- the class r mod π^k merges: there is an n such that, for every z in the class, z and z+d coincide after n
    steps of T and with the same number of divisions -/
def MergedClass (d : G) (k : Nat) (r : G) : Prop :=
  ∃ n, ∀ x, Tn n (r + p^k*x) = Tn n (r + p^k*x + d) ∧ dv n (r + p^k*x) = dv n (r + p^k*x + d)
/-- how many of the 2^k classes merge -/
noncomputable def merged (d : G) (k : Nat) : Nat := ((classes k).filter (fun r => decide (MergedClass d k r))).length

theorem q_count (d : G) (n t : Nat) (z : G) : Tree.q f0 f1 (FuU d) n (t, z) * w2 n =
    w2 n - (((digitsFrom n t z).filter (fun r => decide (MergedClass d (t+n) r))).length : Nat) := by
  induction n generalizing t z with
  | zero =>
    by_cases h : MergedClass d t z
    · have h' : FuU d (t, z) := h
      simp [Tree.q, digitsFrom, h, h', w2]; try grind
    · have h' : ¬ FuU d (t, z) := h
      simp [Tree.q, digitsFrom, h, h', w2]; try grind
  | succ n ih =>
    have a := ih (t+1) z; have b := ih (t+1) (z+p^t)
    simp only [Tree.q, digitsFrom, List.filter_append, List.length_append, w2, f0, f1]
    rw [show t+(n+1) = t+1+n by omega, Rat.natCast_add]
    grind

/-- **Theorem 10.** For every distance d the proportion of classes mod π^k that merge tends to 1:
    for every M ≥ 1, from some k on the unmerged classes are at most 1/M of the total. -/
theorem theorem10 (d : G) (M : Nat) (hM : 1 ≤ M) :
    ∃ k0, ∀ k, k0 ≤ k → M*(2^k - merged d k) ≤ 2^k := by
  have hM' : (0:Rat) < (M:Rat) := by exact_mod_cast hM
  obtain ⟨N, hN⟩ := proportionU d (1/(M:Rat)) (by rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 hM'))
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  have h2 := q_count d k 0 0
  rw [Nat.zero_add] at h2
  have hw := w2_pos k
  have hw2 := w2_cast k
  have hle : merged d k ≤ 2^k := by
    have := List.length_filter_le (fun r => decide (MergedClass d k r)) (classes k)
    rw [(classes_ok k).1] at this; exact this
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hw)
  have h4 : ((2^k - merged d k : Nat):Rat) = w2 k - ((merged d k:Nat):Rat) := by
    have : ((2^k - merged d k + merged d k : Nat):Rat) = ((2^k:Nat):Rat) := by rw [Nat.sub_add_cancel hle]
    rw [Rat.natCast_add] at this; rw [hw2]; grind
  have h5 : Tree.q f0 f1 (FuU d) k (0,0) * w2 k = w2 k - ((merged d k:Nat):Rat) := by
    rw [h2]; rfl
  have h6 : ((M*(2^k - merged d k) : Nat):Rat) ≤ ((2^k:Nat):Rat) := by
    rw [Rat.natCast_mul, h4, ← hw2, ← h5]
    have := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hM')
    have e : (M:Rat)*(1/(M:Rat)*w2 k) = w2 k := by grind
    grind
  exact_mod_cast h6
end G
#print axioms G.theorem10
#print axioms G.classes_ok

namespace G
open Classical
/-! ### The proportion as in the paper: merging decided with at most k digits (Theorem 4) -/
/-- digits needed by the first n steps of T: the maximum of (divisions already made) + 1 if the step is a
    division, + 3 if it is a multiplication -/
def need : Nat → G → Nat
  | 0, _ => 0
  | n+1, z => if Even z then 1 + need n (T z) else max 3 (need n (T z))
theorem dv_le (n : Nat) (z : G) : dv n z ≤ n := by
  induction n generalizing z with
  | zero => simp [dv]
  | succ n ih => simp only [dv]; have := ih (T z); split <;> omega
theorem dv_need (n : Nat) (z : G) : dv n z ≤ need n z ∧ need n z ≤ dv n z + 3 := by
  induction n generalizing z with
  | zero => simp [dv, need]
  | succ n ih => simp only [dv, need]; have := ih (T z); split <;> omega
/-- **Locality lemma** (Theorem 4) -/
theorem locality (n k : Nat) (z x : G) (h : need n z ≤ k) :
    Tn n (z + p^k*x) = Tn n z + 3^(n - dv n z)*(p^(k - dv n z)*x) ∧ dv n (z + p^k*x) = dv n z ∧
      need n (z + p^k*x) = need n z := by
  induction n generalizing k z x with
  | zero => simp only [Tn, dv, need, Nat.sub_zero]; exact ⟨by grind, trivial, trivial⟩
  | succ n ih =>
    by_cases hz : Even z
    · simp only [need, hz, if_true] at h
      obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      have e : z + p^(j+1)*x = z + p*(p^j*x) := by grind
      have s := dim_shift hz (p^j*x)
      have t1 : T (z + p^(j+1)*x) = T z + p^j*x := by rw [e]; simp [T, hz, s.1, s.2]
      have t2 : Even (z + p^(j+1)*x) := by rw [e]; exact s.2
      obtain ⟨a, b, c⟩ := ih j (T z) x (by omega)
      simp only [Tn, dv, need, hz, t2, if_true, t1, a, b, c]
      rw [show n+1-(1+dv n (T z)) = n - dv n (T z) by omega, show j+1-(1+dv n (T z)) = j - dv n (T z) by omega]
      exact ⟨rfl, trivial, trivial⟩
    · simp only [need, hz, if_false] at h
      obtain ⟨j, rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
      have e : z + p^(j+3)*x = z + p^3*(p^j*x) := by grind
      have s := u_shift hz (p^j*x)
      have t2 : ¬ Even (z + p^(j+3)*x) := by rw [e]; exact s.2
      have t1 : T (z + p^(j+3)*x) = T z + p^(j+3)*(3*x) := by
        simp only [T, hz, t2, if_false]; rw [e, s.1]; grind
      obtain ⟨a, b, c⟩ := ih (j+3) (T z) (3*x) (by omega)
      have l := dv_le n (T z)
      simp only [Tn, dv, need, hz, t2, if_false, t1, a, b, c, Nat.zero_add]
      rw [show n+1-dv n (T z) = (n - dv n (T z))+1 by omega]
      exact ⟨by grind, trivial, trivial⟩
/-- z is in M_k(d): z and z+d coincide after n steps, with the same divisions, and k digits are enough to decide it -/
def Decided (d : G) (k : Nat) (z : G) : Prop :=
  ∃ n, Tn n z = Tn n (z+d) ∧ dv n z = dv n (z+d) ∧ need n z ≤ k ∧ need n (z+d) ≤ k
/-- M_k(d) is a union of classes mod π^k -/
theorem decided_class (d : G) (k : Nat) (z x : G) : Decided d k (z + p^k*x) ↔ Decided d k z := by
  have key : ∀ z x : G, Decided d k z → Decided d k (z + p^k*x) := by
    rintro z x ⟨n, h1, h2, h3, h4⟩
    obtain ⟨a, b, c⟩ := locality n k z x h3
    obtain ⟨a', b', c'⟩ := locality n k (z+d) x h4
    have e : z + p^k*x + d = z + d + p^k*x := by grind
    exact ⟨n, by rw [e, a, a', h1, h2], by rw [e, b, b', h2], by omega, by rw [e]; omega⟩
  refine ⟨fun h => ?_, key z x⟩
  have := key _ (-x) h
  rwa [show z + p^k*x + p^k*(-x) = z by grind] at this
/-- a decided class is also merged in the sense of theorem10 -/
theorem decided_merged (d : G) (k : Nat) (r : G) (h : Decided d k r) : MergedClass d k r := by
  obtain ⟨n, h1, h2, h3, h4⟩ := h
  refine ⟨n, fun x => ?_⟩
  obtain ⟨a, b, _⟩ := locality n k r x h3
  obtain ⟨a', b', _⟩ := locality n k (r+d) x h4
  have e : r + p^k*x + d = r + d + p^k*x := by grind
  exact ⟨by rw [e, a, a', h1, h2], by rw [e, b, b', h2]⟩
/-- numerator of f_k(d): how many of the 2^k classes lie in M_k(d) -/
noncomputable def decided (d : G) (k : Nat) : Nat := ((classes k).filter (fun r => decide (Decided d k r))).length

def FuD (d : G) (s : Nat × G) : Prop := Decided d s.1 s.2
theorem qD_zero (d : G) (N : Nat) (m : Nat) (s : Nat × G) (hm : N + 3 ≤ s.1 + m) (h : ∀ x, FuV N 0 d (s.2 + p^s.1*x)) :
    Tree.q f0 f1 (FuD d) m s = 0 := by
  induction m generalizing s with
  | zero =>
    have : FuD d s := by
      have h0 := h 0
      rw [show s.2 + p^s.1*0 = s.2 by grind] at h0
      have hf := h0.merged
      have e := (Vn_Tn N s.2).2
      have b1 := (dv_need (N + od N s.2) s.2).2
      have b2 := (dv_need (N + od N s.2) (s.2+d)).2
      have h2 := hf.2
      exact ⟨N + od N s.2, hf.1, hf.2, by omega, by omega⟩
    simp [Tree.q, this]
  | succ m ih =>
    have a := ih (f0 s) (by simp only [f0]; omega) (fun x => by
      have := h (p*x); simp only [f0]; rwa [show s.2 + p^s.1*(p*x) = s.2 + p^(s.1+1)*x by grind] at this)
    have b := ih (f1 s) (by simp only [f1]; omega) (fun x => by
      have := h (1+p*x); simp only [f1]; rwa [show s.2 + p^s.1*(1+p*x) = s.2 + p^s.1 + p^(s.1+1)*x by grind] at this)
    simp only [Tree.q, a, b]; grind
theorem qD_unif (d : G) (n : Nat) (s : Nat × G) : ∃ N, ∀ m, N ≤ m → Tree.q f0 f1 (FuD d) m s ≤ Tree.q f0 f1 (Fu d) n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : Fu d s
    · obtain ⟨N, h'⟩ := h
      exact ⟨N+3, fun m hm => by rw [qD_zero d N m s (by omega) h']; exact (Tree.q_le 0 s).1⟩
    · exact ⟨0, fun m _ => by have := (Tree.q_le (f := f0) (g := f1) (Fu := FuD d) m s).2; simp only [Tree.q, h, if_false]; exact this⟩
  | succ n ih =>
    obtain ⟨N1, h1⟩ := ih (f0 s); obtain ⟨N2, h2⟩ := ih (f1 s)
    refine ⟨N1+N2+1, fun m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    have := h1 m (by omega); have := h2 m (by omega)
    simp only [Tree.q]; grind
theorem qD_count (d : G) (n t : Nat) (z : G) : Tree.q f0 f1 (FuD d) n (t, z) * w2 n =
    w2 n - (((digitsFrom n t z).filter (fun r => decide (Decided d (t+n) r))).length : Nat) := by
  induction n generalizing t z with
  | zero =>
    by_cases h : Decided d t z
    · have h' : FuD d (t, z) := h
      simp [Tree.q, digitsFrom, h, h', w2]; try grind
    · have h' : ¬ FuD d (t, z) := h
      simp [Tree.q, digitsFrom, h, h', w2]; try grind
  | succ n ih =>
    have a := ih (t+1) z; have b := ih (t+1) (z+p^t)
    simp only [Tree.q, digitsFrom, List.filter_append, List.length_append, w2, f0, f1]
    rw [show t+(n+1) = t+1+n by omega, Rat.natCast_add]
    grind
theorem decided_le (d : G) (k : Nat) : decided d k ≤ 2^k := by
  have := List.length_filter_le (fun r => decide (Decided d k r)) (classes k)
  rw [(classes_ok k).1] at this; exact this

/-- **Theorem 10, with the definition used in the paper.** f_k(d) = decided d k / 2^k tends to 1:
    for every d and every M ≥ 1, from some k on 1 - f_k(d) ≤ 1/M. -/
theorem theorem10_paper (d : G) (M : Nat) (hM : 1 ≤ M) :
    ∃ k0, ∀ k, k0 ≤ k → decided d k ≤ 2^k ∧ M*(2^k - decided d k) ≤ 2^k := by
  have hM' : (0:Rat) < (M:Rat) := by exact_mod_cast hM
  obtain ⟨n, hn⟩ := proportion d (1/(M:Rat)) (by rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.2 hM'))
  obtain ⟨N, hN⟩ := qD_unif d n (0,0)
  refine ⟨N, fun k hk => ⟨decided_le d k, ?_⟩⟩
  have h1 := Rat.le_trans (hN k hk) (hn n (Nat.le_refl _))
  have h2 := qD_count d k 0 0
  rw [Nat.zero_add] at h2
  have hw := w2_pos k
  have hw2 := w2_cast k
  have hle := decided_le d k
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hw)
  have h4 : ((2^k - decided d k : Nat):Rat) = w2 k - ((decided d k:Nat):Rat) := by
    have : ((2^k - decided d k + decided d k : Nat):Rat) = ((2^k:Nat):Rat) := by rw [Nat.sub_add_cancel hle]
    rw [Rat.natCast_add] at this; rw [hw2]; grind
  have h5 : Tree.q f0 f1 (FuD d) k (0,0) * w2 k = w2 k - ((decided d k:Nat):Rat) := by rw [h2]; rfl
  have h6 : ((M*(2^k - decided d k) : Nat):Rat) ≤ ((2^k:Nat):Rat) := by
    rw [Rat.natCast_mul, h4, ← hw2, ← h5]
    have := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hM')
    have e : (M:Rat)*(1/(M:Rat)*w2 k) = w2 k := by grind
    grind
  exact_mod_cast h6
/-! ## Waiting lemma (for the factor 8 of Conjecture B)

  Pair (x, y = 3^k x + c) with x odd and c even: the two points have the same parity, they are odd,
  and both make 3z+u and then three divisions. The new gap c'' is defined by
      π³·c'' = 3c + u(3^k x + c) − 3^k·u(x)            (`NewGap`)
  Final statements: waiting0 (c'' exists), waiting_bridge (it is indeed the new gap), waiting1, waiting2,
  waiting3_unit, waiting3_count.
-/
@[simp] theorem re_4 : (4 : G).re = 4 := rfl
@[simp] theorem im_4 : (4 : G).im = 0 := rfl

/-- the gap after an odd step of both points and three divisions -/
def NewGap (k : Nat) (x c c'' : G) : Prop := p^3*c'' = 3*c + u ((3:G)^k*x + c) - (3:G)^k * u x

theorem p3_cancel {a b : G} (h : p^3*a = p^3*b) : a = b := by
  have h' : p*(p*(p*a)) = p*(p*(p*b)) := by grind
  exact p_cancel (p_cancel (p_cancel h'))

/-- u does not change when a multiple of π³ is added to an odd number -/
theorem u_p3 (z w : G) (hz : ¬ Even z) : u (z + p^3*w) = u z := by
  obtain ⟨s, hs⟩ := odd_form z hz
  have e1 : ∀ Z U : G, Z = U + p^3*s → Z + p^3*w = U + p^3*(s+w) := by
    intro Z U h; subst h; grind
  rw [e1 z (u z) hs, u_spec _ (u_isU z)]

theorem waiting_y {k : Nat} {ε q x c : G} (hε : ε = 1 ∨ ε = -1) (hq : (3:G)^k = ε - p^4*q)
    (hx : ¬ Even x) (hc : Even c) : u ((3:G)^k*x + c) = u (ε * u x + c) := by
  obtain ⟨s, hs⟩ := odd_form x hx
  obtain ⟨t, ht⟩ := (even_iff c).1 hc
  have hU : IsU (ε * u x) := isU_mul hε (u_isU x)
  have hodd : ¬ Even (ε * u x + c) := by rw [ht]; exact isU_odd hU
  have e1 : ∀ X U : G, X = U + p^3*s →
      (ε - p^4*q)*X + c = (ε * U + c) + p^3*(ε*s - p*q*X) := by
    intro X U h; subst h; grind
  rw [hq, e1 x (u x) hs, u_p3 _ _ hodd]

/-- the numerator of c'' is (u(e+c) − e − c) plus a multiple of π⁴, with e = ±u(x) -/
theorem waiting_N {k : Nat} {ε q x c : G} (hε : ε = 1 ∨ ε = -1) (hq : (3:G)^k = ε - p^4*q)
    (hx : ¬ Even x) (hc : Even c) :
    3*c + u ((3:G)^k*x + c) - (3:G)^k * u x
      = (u (ε * u x + c) - ε * u x - c) + p^4*(q * u x - c) := by
  rw [waiting_y hε hq hx hc, hq, p4]
  generalize u (ε * u x + c) = V
  generalize u x = U
  grind

/-- core of the lemma: c'' is even exactly when π⁴ divides u(e+c) − e − c -/
theorem waiting_A {k : Nat} {ε q x c c'' : G} (hε : ε = 1 ∨ ε = -1) (hq : (3:G)^k = ε - p^4*q)
    (hx : ¬ Even x) (hc : Even c) (h : NewGap k x c c'') :
    Even c'' ↔ ValGe 4 (u (ε * u x + c) - ε * u x - c) := by
  unfold NewGap at h
  rw [waiting_N hε hq hx hc] at h
  generalize u (ε * u x + c) - ε * u x - c = D at *
  generalize q * u x - c = E at *
  constructor
  · intro hp
    obtain ⟨m, hm⟩ := (even_iff c'').1 hp
    refine ⟨m - E, ?_⟩
    rw [hm] at h
    grind
  · rintro ⟨m, hm⟩
    rw [hm] at h
    apply (even_iff c'').2
    refine ⟨m + E, ?_⟩
    apply p3_cancel
    rw [h]; grind

/-- **(0)** the gap c'' exists: π³ divides 3c + u(3^k x + c) − 3^k u(x) -/
theorem waiting0 (k : Nat) (x c : G) (hx : ¬ Even x) (hc : Even c) : ∃ c'', NewGap k x c c'' := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  obtain ⟨t, ht⟩ := (even_iff c).1 hc
  have hU : IsU (ε * u x) := isU_mul hε (u_isU x)
  have hodd : ¬ Even (ε * u x + c) := by rw [ht]; exact isU_odd hU
  obtain ⟨s, hs⟩ := odd_form _ hodd
  refine ⟨-s + p*(q * u x - c), ?_⟩
  unfold NewGap
  rw [waiting_N hε hq hx hc]
  generalize u (ε * u x + c) = V at *
  generalize q * u x - c = E
  generalize ε * u x = e at *
  grind

/-- c'' is indeed the new gap: if x' = (3x + u(x))/π³, then 3^k x' + c'' = (3y + u(y))/π³ with y = 3^k x + c -/
theorem waiting_bridge (k : Nat) (x c c'' x' : G) (h : NewGap k x c c'') (hx' : p^3*x' = 3*x + u x) :
    p^3*((3:G)^k*x' + c'') = 3*((3:G)^k*x + c) + u ((3:G)^k*x + c) := by
  unfold NewGap at h
  generalize (3:G)^k = t at *
  generalize u (t*x + c) = V at *
  generalize u x = U at *
  grind

/-- **(1)** if π⁴ divides c (that is w ≥ 4, or c = 0), c'' is even -/
theorem waiting1 (k : Nat) (x c c'' : G) (hx : ¬ Even x) (hc : ValGe 4 c) (h : NewGap k x c c'') :
    Even c'' := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  obtain ⟨s, hs⟩ := hc
  have hpc : Even c := (even_iff c).2 ⟨p^3*s, by rw [hs]; grind⟩
  have hU : IsU (ε * u x) := isU_mul hε (u_isU x)
  have hu : u (ε * u x + c) = ε * u x := by
    have e : ε * u x + c = ε * u x + p^3*(p*s) := by rw [hs]; grind
    rw [e, u_spec _ hU]
  rw [waiting_A hε hq hx hpc h, hu]
  exact ⟨-s, by rw [hs]; grind⟩

/-- **(2)** if w = 3, c'' is odd -/
theorem waiting2 (k : Nat) (x c c'' : G) (hx : ¬ Even x) (hc : Val 3 c) (h : NewGap k x c c'') :
    ¬ Even c'' := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  obtain ⟨s, hs, hodd⟩ := hc
  have hpc : Even c := (even_iff c).2 ⟨p^2*s, by rw [hs]; grind⟩
  have hU : IsU (ε * u x) := isU_mul hε (u_isU x)
  have hu : u (ε * u x + c) = ε * u x := by rw [hs, u_spec _ hU]
  rw [waiting_A hε hq hx hpc h, hu]
  rintro ⟨m, hm⟩
  apply hodd
  apply (even_iff s).2
  refine ⟨-m, ?_⟩
  apply p3_cancel
  rw [hs] at hm
  generalize ε * u x = e at *
  grind

/-- **(3), first part** (true for every even c): the parity of c'' depends on x only through u(x) -/
theorem waiting3_unit (k : Nat) (c x1 x2 c1 c2 : G) (hc : Even c) (h1 : ¬ Even x1) (h2 : ¬ Even x2)
    (hu : u x1 = u x2) (s1 : NewGap k x1 c c1) (s2 : NewGap k x2 c c2) : Even c1 ↔ Even c2 := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  rw [waiting_A hε hq h1 hc s1, waiting_A hε hq h2 hc s2, hu]

/-- π⁴ divides z, in coordinates -/
theorem valGe4_iff (z : G) : ValGe 4 z ↔ z.re % 4 = 0 ∧ z.im % 4 = 0 := by
  constructor
  · rintro ⟨s, rfl⟩; rw [p4]; simp; omega
  · rintro ⟨h1, h2⟩; refine ⟨⟨-(z.re/4), -(z.im/4)⟩, ?_⟩; rw [p4]; ext <;> simp <;> omega

def Q4 (z : G) : Prop := z.re % 4 = 0 ∧ z.im % 4 = 0
instance (z : G) : Decidable (Q4 z) := inferInstanceAs (Decidable (_ ∧ _))
/-- 1 if the unit e gives an odd c'', 0 if it gives an even one -/
def nd (e c : G) : Nat := if Q4 (u (e + c) - e - c) then 0 else 1

theorem four_units_p : (4:G) = p^3*(-p) := by decide

theorem nd_per (e c0 s : G) (hodd : ¬ Even (e + c0)) : nd e (c0 + 4*s) = nd e c0 := by
  have e1 : e + (c0 + 4*s) = (e + c0) + p^3*(-p*s) := by rw [four_units_p]; grind
  have hq : ∀ A : G, Q4 (A - e - (c0 + 4*s)) ↔ Q4 (A - e - c0) := by
    intro A; unfold Q4; simp; omega
  unfold nd
  rw [e1, u_p3 _ _ hodd]
  simp only [hq]

def classes12 : List G := [⟨1,1⟩, ⟨1,3⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨0,2⟩, ⟨2,0⟩]

theorem count_units0 : ∀ c0 ∈ classes12, nd 1 c0 + nd (-1) c0 + nd ⟨0,1⟩ c0 + nd ⟨0,-1⟩ c0 = 2 := by decide
theorem odd_sums0 : ∀ c0 ∈ classes12, ¬ Even (1 + c0) ∧ ¬ Even (-1 + c0) ∧ ¬ Even (⟨0,1⟩ + c0) ∧ ¬ Even (⟨0,-1⟩ + c0) := by
  decide

theorem pw1 : p^1 = (⟨1,1⟩ : G) := by decide
theorem pw2 : p^2 = (⟨0,2⟩ : G) := by decide

/-- if w = 1 or w = 2, exactly two of the four units give an odd c'' -/
theorem count_units (c : G) (hc : Val 1 c ∨ Val 2 c) :
    nd 1 c + nd (-1) c + nd ⟨0,1⟩ c + nd ⟨0,-1⟩ c = 2 := by
  have hdec : c = (⟨c.re % 4, c.im % 4⟩ : G) + 4 * ⟨c.re / 4, c.im / 4⟩ := by ext <;> simp <;> omega
  have hmem : (⟨c.re % 4, c.im % 4⟩ : G) ∈ classes12 := by
    have h6 : (c.re % 4 = 1 ∧ c.im % 4 = 1) ∨ (c.re % 4 = 1 ∧ c.im % 4 = 3) ∨ (c.re % 4 = 3 ∧ c.im % 4 = 1)
        ∨ (c.re % 4 = 3 ∧ c.im % 4 = 3) ∨ (c.re % 4 = 0 ∧ c.im % 4 = 2) ∨ (c.re % 4 = 2 ∧ c.im % 4 = 0) := by
      rcases hc with ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
      · rw [pw1]; unfold Even at hs; simp; omega
      · rw [pw2]; unfold Even at hs; simp; omega
    rcases h6 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> decide
  have key : ∀ c0 s : G, c0 ∈ classes12 →
      nd 1 (c0 + 4*s) + nd (-1) (c0 + 4*s) + nd ⟨0,1⟩ (c0 + 4*s) + nd ⟨0,-1⟩ (c0 + 4*s) = 2 := by
    intro c0 s hm
    obtain ⟨d1, d2, d3, d4⟩ := odd_sums0 c0 hm
    rw [nd_per _ _ _ d1, nd_per _ _ _ d2, nd_per _ _ _ d3, nd_per _ _ _ d4]
    exact count_units0 c0 hm
  rw [hdec]; exact key _ _ hmem

theorem nd_of {e c cc : G} (h : Even cc ↔ ValGe 4 (u (e + c) - e - c)) :
    (if Even cc then 0 else 1 : Nat) = nd e c := by
  rw [valGe4_iff] at h
  have h' : Even cc ↔ Q4 (u (e + c) - e - c) := h
  unfold nd
  by_cases hp : Even cc
  · rw [if_pos hp, if_pos (h'.1 hp)]
  · rw [if_neg hp, if_neg (fun hh => hp (h'.2 hh))]

/-- **(3), second part**: if w = 1 or w = 2, among four odd points x₁..x₄ with the four different
    units (1, −1, i, −i), exactly two give an odd c'' -/
theorem waiting3_count (k : Nat) (c x1 x2 x3 x4 c1 c2 c3 c4 : G) (hc : Val 1 c ∨ Val 2 c)
    (o1 : ¬ Even x1) (o2 : ¬ Even x2) (o3 : ¬ Even x3) (o4 : ¬ Even x4)
    (u1 : u x1 = 1) (u2 : u x2 = -1) (u3 : u x3 = ⟨0,1⟩) (u4 : u x4 = ⟨0,-1⟩)
    (s1 : NewGap k x1 c c1) (s2 : NewGap k x2 c c2) (s3 : NewGap k x3 c c3) (s4 : NewGap k x4 c c4) :
    (if Even c1 then 0 else 1 : Nat) + (if Even c2 then 0 else 1) + (if Even c3 then 0 else 1)
      + (if Even c4 then 0 else 1) = 2 := by
  obtain ⟨ε, q, hε, hq⟩ := pow3 k
  have hpc : Even c := by
    rcases hc with ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
    · exact (even_iff _).2 ⟨s, by grind⟩
    · exact (even_iff _).2 ⟨p*s, by grind⟩
  have a1 := waiting_A hε hq o1 hpc s1
  have a2 := waiting_A hε hq o2 hpc s2
  have a3 := waiting_A hε hq o3 hpc s3
  have a4 := waiting_A hε hq o4 hpc s4
  rw [u1] at a1; rw [u2] at a2; rw [u3] at a3; rw [u4] at a4
  have hc2 := count_units c hc
  rcases hε with rfl | rfl
  · rw [show (1:G) * 1 = 1 by decide] at a1
    rw [show (1:G) * (-1) = -1 by decide] at a2
    rw [show (1:G) * ⟨0,1⟩ = ⟨0,1⟩ by decide] at a3
    rw [show (1:G) * ⟨0,-1⟩ = ⟨0,-1⟩ by decide] at a4
    rw [nd_of a1, nd_of a2, nd_of a3, nd_of a4]; exact hc2
  · rw [show (-1:G) * 1 = -1 by decide] at a1
    rw [show (-1:G) * (-1) = 1 by decide] at a2
    rw [show (-1:G) * ⟨0,1⟩ = ⟨0,-1⟩ by decide] at a3
    rw [show (-1:G) * ⟨0,-1⟩ = ⟨0,1⟩ by decide] at a4
    rw [nd_of a1, nd_of a2, nd_of a3, nd_of a4]; omega
/-- a case with numbers: k = 2, x = 1, c = 1+i (w = 1). The new gap is 2+i, odd -/
example : NewGap 2 1 ⟨1,1⟩ ⟨2,1⟩ ∧ ¬ Even (⟨2,1⟩ : G) ∧ Val 1 (⟨1,1⟩ : G) := by
  refine ⟨by unfold NewGap; decide, by decide, ⟨1, by decide, by decide⟩⟩

/-! ## The unit is random and independent of the past; the fair coin

  `orb a 0 z t` is the state of the orbit of z + a after t digits (t steps of division time):
  v = value at the last free time, r = pending divisions (r = 0: free time), m = multiplications.
  The past up to time t is fixed by z modulo π^t; the later digits are s, in z + π^t·s.
  Final statements: unit_uniform, fair_coin_time, fair_coin.
-/
theorem orb_is_free (a : G) (z : G) (t : Nat) (s : G) (h : (orb a 0 z t).r = 0) :
    (orb a 0 (z + p^t*s) t).r = 0 ∧ (orb a 0 (z + p^t*s) t).m = (orb a 0 z t).m ∧
    (orb a 0 (z + p^t*s) t).v = (orb a 0 z t).v + 3^(orb a 0 z t).m * s := by
  obtain ⟨h1, h2, _, h4⟩ := orb_shift a 0 z t s
  rcases h4 with ⟨_, hv⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
  · exact ⟨by rw [h1, h], h2, hv⟩
  · omega
  · omega

theorem uu_alg1 {T y q v s e r : G} (hy : T*y = 1 + p^3*q) (hr : v + T*s = e + p^3*r) :
    s = y*(e - v) + p^3*(y*r - q*s) := by
  have h1 : T*s = e - v + p^3*r := by grind
  have h2 : s = (T*y)*s - p^3*q*s := by rw [hy]; grind
  have h3 : (T*y)*s = y*(T*s) := by grind
  calc s = (T*y)*s - p^3*q*s := h2
    _ = y*(T*s) - p^3*q*s := by rw [h3]
    _ = y*(e - v + p^3*r) - p^3*q*s := by rw [h1]
    _ = y*(e - v) + p^3*(y*r - q*s) := by grind

theorem uu_alg2 {T y q v e w : G} (hy : T*y = 1 + p^3*q) :
    v + T*(y*(e - v) + p^3*w) = e + p^3*(q*(e - v) + T*w) := by
  calc v + T*(y*(e - v) + p^3*w) = v + (T*y)*(e - v) + p^3*(T*w) := by grind
    _ = v + (1 + p^3*q)*(e - v) + p^3*(T*w) := by rw [hy]
    _ = e + p^3*(q*(e - v) + T*w) := by grind

/-- **the unit is uniform and independent of the past**: at a free time after t digits, whatever the
    past (z modulo π^t), for every unit e the later digits s that make the point odd with
    unit e form exactly one class modulo π³, that is one in eight -/
theorem unit_uniform (a z : G) (t : Nat) (h : (orb a 0 z t).r = 0) (e : G) (he : IsU e) :
    ∃ s0, ∀ s, (¬ Even (orb a 0 (z + p^t*s) t).v ∧ u (orb a 0 (z + p^t*s) t).v = e) ↔
      ∃ w, s = s0 + p^3*w := by
  obtain ⟨y, q, hy⟩ := inv3q (orb a 0 z t).m 3
  refine ⟨y*(e - (orb a 0 z t).v), fun s => ?_⟩
  rw [(orb_is_free a z t s h).2.2]
  generalize (orb a 0 z t).v = v
  generalize (3:G)^(orb a 0 z t).m = T at hy ⊢
  constructor
  · rintro ⟨ho, hu⟩
    obtain ⟨r, hr⟩ := odd_form _ ho
    rw [hu] at hr
    exact ⟨y*r - q*s, uu_alg1 hy hr⟩
  · rintro ⟨w, rfl⟩
    rw [uu_alg2 hy]
    exact ⟨odd_not _ he, u_spec _ he⟩

/-- three steps from a free time with an odd value: one reaches a free time with value (3v+u)/π³ -/
theorem orb_three (a z : G) (t : Nat) (h : (orb a 0 z t).r = 0) (ho : ¬ Even (orb a 0 z t).v) :
    (orb a 0 z (t+3)).r = 0 ∧ (orb a 0 z (t+3)).m = (orb a 0 z t).m + 1 ∧
    (orb a 0 z (t+3)).v = half3 (orb a 0 z t).v := by
  have e : orb a 0 z (t+3) = stp (stp (stp (orb a 0 z t))) := rfl
  rw [e]; clear e
  generalize orb a 0 z t = o at *
  obtain ⟨v, r, m, P⟩ := o
  simp only at h ho
  subst h
  simp [stp, ho]

theorem pow3_add (a b : Nat) : (3:G)^(a+b) = 3^a * 3^b := by
  induction b with
  | zero => have : (3:G)^0 = 1 := rfl; rw [this]; show (3:G)^a = 3^a * 1; grind
  | succ b ih =>
    have e1 : (3:G)^(a+(b+1)) = 3^(a+b)*3 := rfl
    have e2 : (3:G)^(b+1) = 3^b*3 := rfl
    rw [e1, e2, ih]; grind

theorem odd_pow3 (k : Nat) : ¬ Even ((3:G)^k) := by
  obtain ⟨e, q, he, hq⟩ := pow3 k
  rw [hq, show e - p^4*q = e + p*(-(p^3*q)) by grind]
  exact isU_odd (by rcases he with rfl | rfl <;> decide)

theorem gap_alg {T X c MX MY UX UY : G} (m1 : p^3*MX = 3*X + UX)
    (m2 : p^3*MY = 3*(T*X + c) + UY) : p^3*(MY - T*MX) = 3*c + UY - T*UX := by grind

/-- level of the pair (z, z+d) after t digits: how many more multiplications the second point has made -/
def level (d z : G) (t : Nat) : Nat := (orb d 0 z t).m - (orb 0 0 z t).m
/-- gap of the pair (z, z+d) after t digits: y − 3^level·x -/
def sca (d z : G) (t : Nat) : G := (orb d 0 z t).v - 3^(level d z t) * (orb 0 0 z t).v

theorem fair_coin_one (d z : G) (t : Nat) (hx : (orb 0 0 z t).r = 0) (hy : (orb d 0 z t).r = 0)
    (hm : (orb 0 0 z t).m ≤ (orb d 0 z t).m) (hpc : Even (sca d z t)) (S : G)
    (ho : ¬ Even (orb 0 0 (z + p^t*S) t).v) :
    (orb 0 0 (z + p^t*S) (t+3)).r = 0 ∧ (orb d 0 (z + p^t*S) (t+3)).r = 0 ∧
    NewGap (level d z t) (orb 0 0 (z + p^t*S) t).v (sca d z t) (sca d (z + p^t*S) (t+3)) := by
  obtain ⟨a1, a2, a3⟩ := orb_is_free 0 z t S hx
  obtain ⟨b1, b2, b3⟩ := orb_is_free d z t S hy
  have hk : (orb d 0 z t).m = level d z t + (orb 0 0 z t).m := by unfold level; omega
  have hY : (orb d 0 (z + p^t*S) t).v = 3^(level d z t) * (orb 0 0 (z + p^t*S) t).v + sca d z t := by
    rw [a3, b3, hk, pow3_add]
    unfold sca
    generalize (3:G)^(level d z t) = K
    generalize (3:G)^(orb 0 0 z t).m = M
    grind
  have hoY : ¬ Even (orb d 0 (z + p^t*S) t).v := by
    rw [hY]
    obtain ⟨tc, htc⟩ := (even_iff _).1 hpc
    rw [htc]; exact odd_add (odd_mul (odd_pow3 _) ho) _
  obtain ⟨c1, c2, c3⟩ := orb_three 0 (z + p^t*S) t a1 ho
  obtain ⟨e1, e2, e3⟩ := orb_three d (z + p^t*S) t b1 hoY
  refine ⟨c1, e1, ?_⟩
  have hl : level d (z + p^t*S) (t+3) = level d z t := by unfold level; rw [c2, e2, a2, b2]; omega
  have hs : sca d (z + p^t*S) (t+3)
      = half3 (orb d 0 (z + p^t*S) t).v - 3^(level d z t) * half3 (orb 0 0 (z + p^t*S) t).v := by
    unfold sca; rw [hl, c3, e3]
  have m1 := half3_spec ho
  have m2 := half3_spec hoY
  conv at m2 => rhs; rw [hY]
  unfold NewGap
  rw [hs]
  exact gap_alg m1 m2

/-- after the three steps the pair is again at a common free time -/
theorem fair_coin_time (d z : G) (t : Nat) (hx : (orb 0 0 z t).r = 0) (hy : (orb d 0 z t).r = 0)
    (hm : (orb 0 0 z t).m ≤ (orb d 0 z t).m) (hpc : Even (sca d z t)) (S : G)
    (ho : ¬ Even (orb 0 0 (z + p^t*S) t).v) :
    (orb 0 0 (z + p^t*S) (t+3)).r = 0 ∧ (orb d 0 (z + p^t*S) (t+3)).r = 0 :=
  ⟨(fair_coin_one d z t hx hy hm hpc S ho).1, (fair_coin_one d z t hx hy hm hpc S ho).2.1⟩

/-- **the fair coin**. Pair (z, z+d) at a common free time after t digits, with an even gap that π divides
    once or twice (w = 1 or 2). Whatever the past, the later digits s for which the two points are
    odd form four classes modulo π³, one for each unit; the parity of the gap three steps later
    depends only on the class, and the gap is odd in exactly two of the four classes -/
theorem fair_coin (d z : G) (t : Nat) (hx : (orb 0 0 z t).r = 0) (hy : (orb d 0 z t).r = 0)
    (hm : (orb 0 0 z t).m ≤ (orb d 0 z t).m) (hc : Val 1 (sca d z t) ∨ Val 2 (sca d z t)) :
    ∃ s1 s2 s3 s4 : G,
      (∀ s, ¬ Even (orb 0 0 (z + p^t*s) t).v ↔
          ∃ w, s = s1 + p^3*w ∨ s = s2 + p^3*w ∨ s = s3 + p^3*w ∨ s = s4 + p^3*w) ∧
      (∀ w, u (orb 0 0 (z + p^t*(s1 + p^3*w)) t).v = 1 ∧ u (orb 0 0 (z + p^t*(s2 + p^3*w)) t).v = -1 ∧
            u (orb 0 0 (z + p^t*(s3 + p^3*w)) t).v = ⟨0,1⟩ ∧
            u (orb 0 0 (z + p^t*(s4 + p^3*w)) t).v = ⟨0,-1⟩) ∧
      (∀ w1 w2 w3 w4,
        (if Even (sca d (z + p^t*(s1 + p^3*w1)) (t+3)) then 0 else 1 : Nat)
        + (if Even (sca d (z + p^t*(s2 + p^3*w2)) (t+3)) then 0 else 1)
        + (if Even (sca d (z + p^t*(s3 + p^3*w3)) (t+3)) then 0 else 1)
        + (if Even (sca d (z + p^t*(s4 + p^3*w4)) (t+3)) then 0 else 1) = 2) := by
  have hpc : Even (sca d z t) := by
    rcases hc with ⟨s, h, _⟩ | ⟨s, h, _⟩
    · rw [h]; exact (even_iff _).2 ⟨s, by grind⟩
    · rw [h]; exact (even_iff _).2 ⟨p*s, by grind⟩
  obtain ⟨s1, h1⟩ := unit_uniform 0 z t hx 1 (by decide)
  obtain ⟨s2, h2⟩ := unit_uniform 0 z t hx (-1) (by decide)
  obtain ⟨s3, h3⟩ := unit_uniform 0 z t hx ⟨0,1⟩ (by decide)
  obtain ⟨s4, h4⟩ := unit_uniform 0 z t hx ⟨0,-1⟩ (by decide)
  refine ⟨s1, s2, s3, s4, ?_, ?_, ?_⟩
  · intro s; constructor
    · intro ho
      rcases u_isU (orb 0 0 (z + p^t*s) t).v with hu | hu | hu | hu
      · obtain ⟨w, hw⟩ := (h1 s).1 ⟨ho, hu⟩; exact ⟨w, .inl hw⟩
      · obtain ⟨w, hw⟩ := (h2 s).1 ⟨ho, hu⟩; exact ⟨w, .inr (.inl hw)⟩
      · obtain ⟨w, hw⟩ := (h3 s).1 ⟨ho, hu⟩; exact ⟨w, .inr (.inr (.inl hw))⟩
      · obtain ⟨w, hw⟩ := (h4 s).1 ⟨ho, hu⟩; exact ⟨w, .inr (.inr (.inr hw))⟩
    · rintro ⟨w, hw | hw | hw | hw⟩
      · exact ((h1 s).2 ⟨w, hw⟩).1
      · exact ((h2 s).2 ⟨w, hw⟩).1
      · exact ((h3 s).2 ⟨w, hw⟩).1
      · exact ((h4 s).2 ⟨w, hw⟩).1
  · intro w
    exact ⟨((h1 _).2 ⟨w, rfl⟩).2, ((h2 _).2 ⟨w, rfl⟩).2, ((h3 _).2 ⟨w, rfl⟩).2, ((h4 _).2 ⟨w, rfl⟩).2⟩
  · intro w1 w2 w3 w4
    obtain ⟨o1, v1⟩ := (h1 _).2 ⟨w1, rfl⟩
    obtain ⟨o2, v2⟩ := (h2 _).2 ⟨w2, rfl⟩
    obtain ⟨o3, v3⟩ := (h3 _).2 ⟨w3, rfl⟩
    obtain ⟨o4, v4⟩ := (h4 _).2 ⟨w4, rfl⟩
    obtain ⟨_, _, q1⟩ := fair_coin_one d z t hx hy hm hpc _ o1
    obtain ⟨_, _, q2⟩ := fair_coin_one d z t hx hy hm hpc _ o2
    obtain ⟨_, _, q3⟩ := fair_coin_one d z t hx hy hm hpc _ o3
    obtain ⟨_, _, q4⟩ := fair_coin_one d z t hx hy hm hpc _ o4
    exact waiting3_count _ _ _ _ _ _ _ _ _ _ hc o1 o2 o3 o4 v1 v2 v3 v4 q1 q2 q3 q4
end G
#print axioms G.waiting0
#print axioms G.waiting_bridge
#print axioms G.waiting1
#print axioms G.waiting2
#print axioms G.waiting3_unit
#print axioms G.waiting3_count
#print axioms G.unit_uniform
#print axioms G.fair_coin_time
#print axioms G.fair_coin
