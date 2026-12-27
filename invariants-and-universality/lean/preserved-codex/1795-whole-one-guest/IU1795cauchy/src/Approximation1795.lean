import QuotientModel1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}} {α : Type (u+2)} [NormedAddCommGroup α]
open Filter Topology

variable (p : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
variable {C₀ : S.{u}} (q : Seqs p C₀)
variable (L : Classes p q X)
variable (d₀ : Evaluation V N X P₀ E₀ A₀ I₀ Y D₀ (normAddGroupNorm α))

def Approx (X D₀ Y h g v i a : S.{u}) :=
  ∃ x ∈ X, pairSet i x ∈ h ∧ ∃ y ∈ X, pairSet a y ∈ g ∧ below D₀ Y x y (pairSet v i)

include d₀ in
theorem approxD (c : Frame V m) (hh : h ∈ V) (hg : g ∈ V) :
    Relation c (Approx X D₀ Y h g (N.tick 1)) :=
  fun i a => (con c d₀.space).some (((con c hh).edge i.wk (var c)).and
    ((con c d₀.space).some (((con c hg).edge a.wk.wk (var c)).and
      (belowD d₀.distance d₀.values (var c).wk (var c)
        ((con c (c.down d₀.omega (N.mem 1))).pair i.wk.wk)))))

theorem approxIff (hn : SetFunction O X h) (gn : SetFunction U X g)
    (read : ∀ a d, pairSet a d ∈ g → d₀.val d = p.val a)
    (ha : a ∈ U) {k : ℕ} (eq : i.Equiv (N.tick k)) :
    Approx X D₀ Y h g (N.tick 1) i a ↔ dist (sample d₀ hn k) (p.val a) < dyad 1 k := by
  rw [dist_eq_norm]
  constructor
  · rintro ⟨x,hx,u,y,hy,v,r,hr,w,t⟩
    rw [← read _ _ v, ← ofEdge d₀ hn eq u]
    exact (readsBelow d₀ hx hy 1 k).mp
      ⟨_,hr,w,(PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp t⟩
  intro s
  obtain ⟨x,hx⟩ := atEdge N hn k
  obtain ⟨y,hy,v⟩ := (gn.2 _ ha).1
  rw [← read _ _ v] at s
  obtain ⟨r,hr,w,t⟩ := (readsBelow d₀ x hy 1 k).mpr s
  exact ⟨_,x,(shift eq).mpr hx,_,hy,v,_,hr,w,
    (PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mpr t⟩

theorem approximate (c : Frame V m) (choice : InternalChoice V) (eq : d₀.val = L.val)
    (hh : h ∈ V) (hn : SetFunction O X h) :
    ∃ f ∈ V, ∃ fn : SetFunction O U f, ∀ k, dist (sample d₀ hn k) (sample p fn k) < dyad 1 k := by
  obtain ⟨g,hg,gn,v⟩ := constants p q L c
  rw [← eq] at v
  have rel : Relation c (Approx X D₀ Y h g (N.tick 1)) := approxD d₀ c hh hg
  obtain ⟨r,hr,b,u⟩ := rel.collect p.omega p.space
  have total (i) (hi : i ∈ O) : ∃ j ∈ U, pairSet i j ∈ r := by
    obtain ⟨k,s⟩ := N.enum _ hi
    obtain ⟨a,ha,w⟩ := dense p q L (atEdge N hn k).1 (ε := dyad 1 k) (by unfold dyad; positivity)
    rw [← eq] at w
    exact ⟨_,ha,(u _ hi _ ha).mpr ((approxIff p d₀ hn gn v ha s).mpr w)⟩
  obtain ⟨f,hf,fn,t⟩ := choice p.omega p.space hr b total
  refine ⟨_,hf,fn,fun k => ?_⟩
  obtain ⟨ha,e⟩ := atEdge N fn k
  exact (approxIff p d₀ hn gn v ha (.refl _)).mp
    ((u _ (N.mem k) _ ha).mp (PSet.subset_iff.mp t e))

end IU1795.Ordinary.Cauchy
end
