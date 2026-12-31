import Directed.Visits
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

open Design
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {O : Real M}

theorem actual_upper (ad : AD M) (g : DegreeMap J) (q : Coded F)
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (s : Sampler μ) (w : Inside w₀)
    (h : High J P C) (p : TLe C B)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (st : ∀ X, TLe B X → StableLabel J X ∧ StableAt F X)
    (u : Available J F μ w₀ P B) :
    (design M).UpperLaw J F μ w₀ P C B Q := by
  let d := design M
  have t (j) (v : 0 < j) : AE (fun R => ∀ b, ∃ T, TLe b T ∧ d.Reached J F μ w₀ P B Q j R T) := by
    apply ((random_ae P).both (u j v)).mono
    rintro R ⟨r,z⟩ b
    obtain ⟨T,e,n,I,y⟩ := z b
    have a := y.2.2.1
    obtain ⟨D₀,k⟩ := plans (I:=I) (n:=n) ad (fun i l => low _ (a i l).1)
    obtain ⟨Z,l⟩ := (shared_visit ad g q f k (fun i l => st _ (a i l).1) r).exists_mem
    exact ⟨join T (Program.readout Z d.bits),e.trans (join_l _ _),T,n,I,D₀,Z,y,rfl,l⟩
  obtain ⟨k,z⟩ := uniform_precision ad (d.reachedD g q s w P B Q)
    (d.reached_closed _ _ _ _ _ _ _) t P
  refine ⟨k,((random_ae P).both z).mono ?_⟩
  rintro R ⟨r,b⟩
  refine ⟨r,?_⟩
  intro O v j e
  obtain ⟨T,n,I,D₀,Z,c,y,m⟩ := b O v j e
  exact ⟨T,n,I,D₀,Z,c,y,resolve_position ad g h p r low
    (fun X _ _ l => (actual_channel ad l.1 X).1) c y m⟩

theorem actual_root_law (ad : AD M) (g : DegreeMap J) (law : imageLaw J P)
    (h : High J P C) (p : TLe C B)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (st : ∀ X, TLe B X → StableLabel J X) :
    (design M).UpperLaw J (rootField J P) (fun R _ => R) (fun _ => 1) P C B Q :=
  actual_upper ad g (root_coded g P) (fun x y e => root_same (g.2.2 x y e) P)
    (fun r _ => r) (inside_const 1) h p low (fun X l => ⟨st X l,root_stable (st X l) P⟩)
    (root_available ad g law B)

/-- This precise alternative uses no digit or label-stability premise.
The second branch packages the remaining analytic slice problem. -/
theorem ordinary_actual {K L : Real M → M.obj} (ad : AD M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (law : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧ ∀ Q A₀, ∃ C,
        TLe A₀ C ∧ TLe Q C ∧ High J P C ∧
        (∀ B, TLe C B → (design M).PrefixLaw J P C B) ∧
        (((∀ X, TLe C X → StableLabel J X) ∧
        (∀ B, TLe C B → (design M).UpperLaw J (rootField J P) (fun R _ => R) (fun _ => 1) P C B Q) ∧
        ∀ F μ w₀, Coded F → (∀ x y, degree x = degree y → Same (F x) (F y)) →
          Sampler μ → Inside w₀ → ∀ B, TLe C B →
          (∀ X, TLe B X → StableAt F X) → Available J F μ w₀ P B →
          (design M).UpperLaw J F μ w₀ P C B Q) ∨ ∀ X, TLe C X → Labels.BadSlice J X) := by
  obtain ⟨J,g,a,h,y,z⟩ := ordinary_degree_rectangles ad field l v law
  refine ⟨J,g,a,h,y,fun Q A₀ => ?_⟩
  obtain ⟨H,b,rfl⟩ := (degree_graph_iff K).mp field
  have eq : J = composed M H L := by
    funext X
    obtain ⟨Y,u⟩ := l.2.1 X
    exact (a X Y u).trans (congrArg (IU823FO.read M H) u.symm)
  obtain ⟨b₀,f,r⟩ := (design M).prefix_law (z Q).1
  obtain ⟨b₁,t⟩ := (z Q).2
  have dich : ∃ c, (∀ X, TLe c X → StableLabel J X) ∨ (∀ X, TLe c X → Labels.BadSlice J X) := by
    rcases Labels.stable_or_bad ad g (h.translated g) with ⟨c,u⟩|⟨c,u⟩
    · exact ⟨c,.inl u⟩
    exact ⟨c,.inr u⟩
  obtain ⟨c,j⟩ := dich
  obtain ⟨C,u,x⟩ := high_exists ad b v (law.translated field) (join A₀ (join b₀ (join b₁ c)))
  rw [←eq] at x
  have o := (join_r _ _).trans u
  have q := (join_l _ _).trans o
  have p := (join_l _ _).trans ((join_r _ _).trans o)
  have e := (join_r _ _).trans ((join_r _ _).trans o)
  have low B (l : TLe C B) X (w : TLe B X) := t X (p.trans (l.trans w))
  refine ⟨C,(join_l _ _).trans u,f.trans q,x,fun B l => r B (q.trans l) C l,?_⟩
  rcases j with st|bad
  · have m X (w : TLe C X) := st X (e.trans w)
    exact .inl ⟨m,fun B l => actual_root_law ad g h x l (low B l)
      (fun X w => m X (l.trans w)),fun _ _ _ d f s b B l o a =>
        actual_upper ad g d f s b x l (low B l) (fun X w => ⟨m X (l.trans w),o X w⟩) a⟩
  exact .inr fun X w => bad X (e.trans w)

end Product

end Directed
