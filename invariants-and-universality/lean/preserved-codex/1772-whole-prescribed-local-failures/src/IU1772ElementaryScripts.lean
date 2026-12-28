import IU1772ElementaryOps
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem unlast (k : Nat) (fn : IsFunc (num (k+1)) T F) :
    ∃ x ∈ T, IsFunc (num k) T (part (num k) T F) ∧
      F = insert (pair (num k) x) (part (num k) T F) := by
  obtain ⟨x,p,u⟩ := fn.2 _ (num_step k).1
  refine ⟨x,(pair_mem_prod.mp (fn.1 p)).2,⟨fun _ a => (mem_inter.mp a).2,?_⟩,?_⟩
  · intro j b
    obtain ⟨y,m,l⟩ := fn.2 j ((num_step k).2.1 _ b)
    exact ⟨_,part_pair.mpr ⟨m,b,(pair_mem_prod.mp (fn.1 m)).2⟩,
      fun _ q => l _ (part_pair.mp q).1⟩
  apply ZFSet.ext
  intro z
  rw [mem_insert_iff]
  constructor
  · intro h
    obtain ⟨i,l,y,q,rfl⟩ := mem_prod.mp (fn.1 h)
    rcases (num_step k).2.2 _ l with b|b
    · exact .inr (part_pair.mpr ⟨h,b,q⟩)
    subst i
    exact .inl (congrArg (pair (num k)) (u y h))
  exact fun h => h.elim (fun b => b.symm ▸ p) (fun m => (mem_inter.mp m).1)

theorem finite_tables (W : Space N) (um : U ∈ N) (idx : Indexed N n)
    (om : O ∈ N) (o : Digits O) (os : O ⊆ n) (sub : Y ⊆ U) (oy : O ⊆ Y)
    (pairs : PairClosed Y)
    (add : ∀ x ∈ Y, ∀ f ∈ Y, Reach.Bunch N n U f → insert x f ∈ Y)
    (ty : T ⊆ Y) (k : Nat) (fn : IsFunc (num k) T F) :
    F ∈ Y ∧ Reach.Bunch N n U F := by
  induction k generalizing F with
  | zero =>
    have eq : F = ∅ := by
      apply ZFSet.ext
      intro z
      constructor
      · intro l
        obtain ⟨i,e,_⟩ := mem_prod.mp (fn.1 l)
        exact (notMem_empty _ e).elim
      exact fun e => (notMem_empty _ e).elim
    exact eq.symm ▸ And.intro (oy (o.mem 0)) (Reach.bunch_zero W om o)
  | succ k ih =>
    obtain ⟨x,m,p,r⟩ := unlast k fn
    obtain ⟨l,q⟩ := ih p
    have d := pairs _ (oy (o.mem k)) _ (ty m)
    rw [r]
    exact ⟨add _ d _ l q,Reach.bunch_step W om o idx os q (W.down um (sub d)) (sub d)⟩

theorem programs (W : Space N) (um : U ∈ N) (idx : Indexed N n)
    (om : O ∈ N) (o : Digits O) (os : O ⊆ n) (sub : Y ⊆ U) (oy : O ⊆ Y)
    (pairs : PairClosed Y)
    (add : ∀ x ∈ Y, ∀ f ∈ Y, Reach.Bunch N n U f → insert x f ∈ Y)
    (sc : Scripts N O C) (code : ∀ c ∈ C, ∃ φ, Encodes c φ) : C ⊆ Y := by
  have ty : tape O ⊆ Y := by
    intro z k
    obtain ⟨x,u,v,b,rfl⟩ := mem_prod.mp k
    obtain ⟨y,q,w,r,rfl⟩ := mem_prod.mp b
    exact pairs _ (oy u) _ (pairs _ (oy q) _ (oy r))
  intro c cc
  obtain ⟨_,l,F,rfl,_⟩ := code c cc
  obtain ⟨m,_,d,p,_,fn,_⟩ := (sc.2 _ _).mp cc
  obtain ⟨k,rfl⟩ := (o.2 _).mp p
  exact pairs _ (oy m) _ (finite_tables W um idx om o os sub oy pairs add ty k fn).1

end MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
end
