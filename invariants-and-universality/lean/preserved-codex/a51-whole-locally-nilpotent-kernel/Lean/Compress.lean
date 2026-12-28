module

public import Quantified
public import Horizontal

/-!
Use finitely many of the original logarithmic color reductions.
Each reduction enlarges its fixed test once by Frame. Each test has
its *own* growth exponent from a finitely generated nilpotent subgroup.
No uniform estimate in the nilpotence class occurs here.
-/
@[expose] public section
noncomputable section
namespace Weiss.Lift
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [Countable G] {K : Subgroup G}
  {S U : Set G} {t : G}

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | i+1, x => tower i (2^x)

def cost (r : ℕ) := r*((1+r+1)*7)

theorem costControlled {M : ℕ → ℕ} (u : Controlled M) : Controlled (fun x => cost (M x)) :=
  u.mul ((((Controlled.const 1).add u).add (.const 1)).mul (.const 7))

omit [Countable G] in
theorem localGrowth (nil : LocallyNilpotent K) (hs : Test S) (sk : S ⊆ (K : Set G)) :
    ∃ d, Poly S 1 d := by
  have := nil.finite hs.fin sk
  exact ⟨_,nil_poly (K := Subgroup.closure S) hs.fin hs.one Subgroup.subset_closure le_rfl⟩

theorem reduce (ha : BorelAction G X) (nil : LocallyNilpotent K)
    (nt : t ∈ Subgroup.normalizer K) (i : ℕ)
    (hs : Test S) (sk : S ⊆ (K : Set G)) {M : ℕ → ℕ} (u : Controlled M) :
    ∃ p e : ℕ, ∀ x : ℕ, 2 ≤ x →
      ∃ U : Set G, S^(M (tower i x)) ⊆ U ∧ ∃ f : X → Fin (x^e), ColorLevel K t U p f := by
  induction i generalizing S M with
  | zero =>
    obtain ⟨d,b⟩ := localGrowth nil hs sk
    have c := (((Controlled.const 2).mul (costControlled u)).add (.const 1)).power d
    obtain ⟨e,h⟩ := ((Controlled.const 3).mul (c.power 4)).add (.const 1)
    refine ⟨packingConstant d,e,fun x hx => ?_⟩
    obtain ⟨r,w,lim,pk⟩ := packed_radius hs b (M x)
    obtain ⟨f,v⟩ := PackAt.initial ha pk (sub_pow sk _) nt
    refine ⟨_,pow_subset_pow_right hs.one (w.trans (by omega)),v.enlarge ?_⟩
    have bound := b (2*r)
    rw [one_mul] at bound
    have z := bound.trans (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left 2 lim)) d)
    exact (Nat.succ_le_succ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left z 4))).trans (h x hx)
  | succ i ih =>
    obtain ⟨d,b⟩ := localGrowth nil hs sk
    obtain ⟨p,e,z⟩ := ih (hs.frame t) (frame_sub nt sk)
      ((Controlled.const 6).mul (costControlled u))
    obtain ⟨a,l⟩ := ((Controlled.id.mul (.const (e+1))).mul (.const 2)).power p
    refine ⟨packingConstant d,a,fun x hx => ?_⟩
    have wide : 2 ≤ 2^x := le_trans (by omega : 2 ≤ x+1) (power_two_bound x)
    obtain ⟨U,expands,f,old⟩ := z (2^x) wide
    obtain ⟨r,w,lim,pk⟩ := packed_radius hs b (M (tower (i+1) x))
    have sub : Frame t (S^(2*r)) ^ 3 ⊆ U := by
      apply (pow_subset_pow_left (frame_power _ _ _)).trans
      rw [← pow_mul]
      apply Subset.trans _ expands
      apply pow_subset_pow_right (hs.frame _).one
      change 2*r*3 ≤ 6*cost (M (tower (i+1) x))
      exact (show 2*r*3 = 6*r by omega).le.trans (Nat.mul_le_mul_left 6 lim)
    have budget : (2^x)^e ≤ 2^(x*(e+1)) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ _))
    obtain ⟨g,v⟩ := PackAt.compress ha pk (sub_pow sk _) nt sub old budget
      (Nat.mul_pos (by omega) (Nat.succ_pos _))
    exact ⟨_,pow_subset_pow_right hs.one (w.trans (by omega)),v.enlarge (l _ hx)⟩

theorem simultaneous (ha : BorelAction G X) (nil : LocallyNilpotent K) [K.Normal]
    (hs : Test S) (sk : S ⊆ (K : Set G)) (hu : U.Finite) (i : ℕ) :
    ∃ e : ℕ, ∀ x : ℕ, 2 ≤ x → ∃ f : X → Fin (x^e), Fibers f ∧
      ∀ t ∈ U, Blocks K t (S^(tower i x)) f := by
  induction U,hu using Set.Finite.induction_on with
  | empty =>
    exact ⟨0,fun x _ => ⟨fun _ => ⟨0,by simp⟩,fun _ => borel_const _,fun _ h => h.elim⟩⟩
  | @insert t U _ _ ih =>
    obtain ⟨a,b⟩ := ih
    obtain ⟨_,e,h⟩ := reduce ha nil (Window.norm t) i hs sk Controlled.id
    refine ⟨e+a,fun x hx => ?_⟩
    obtain ⟨V,w,g,p⟩ := h x hx
    obtain ⟨f,v,q⟩ := b x hx
    rw [pow_add]
    let j : Fin (x^e) × Fin (x^a) ≃ Fin (x^e*x^a) := finProdFinEquiv
    refine ⟨_,(p.fibers.pair v).map j,?_⟩
    rintro r (rfl|u)
    · obtain ⟨C,hc,sc,z⟩ := p.blocks
      exact ⟨C,hc,sc,fun _ _ s m => z _ _ (s.mono w) (congrArg Prod.fst (j.injective m))⟩
    obtain ⟨C,hc,sc,z⟩ := q r u
    exact ⟨C,hc,sc,fun _ _ s m => z _ _ s (congrArg Prod.snd (j.injective m))⟩

end Weiss.Lift
