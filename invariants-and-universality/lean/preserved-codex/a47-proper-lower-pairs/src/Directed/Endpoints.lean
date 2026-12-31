import Directed.UpperLaw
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


namespace Design
variable {d : Design M}

/-- The unconditional numerical consequences on the checked inverse
rectangles. This version takes a finite prefix of the actual vertex
sequence and gives a reciprocal bound for every higher same-label copy. -/
def PrefixLaw (d : Design M) (J : Real M → M.obj) (P C B : Real M) :=
  ∃ k, AE (fun R => MartinLof P R ∧ ∀ T, TLe (join k (join P R)) T →
    ∃ X Z G₀ D₀, rectangle J B P R T X Z G₀ D₀ ∧
      (∀ i j, Same (rootField J P (entry M G₀ i)) (rootField J P (entry M G₀ j))) ∧
      ∀ n, 0 < n →
        (∀ j, CoversAt (fun _ => R) j (unionClass (rootField J P) G₀ n)) ∧
        ∃ ρ : Mixture M, ρ.width = n ∧ ρ.atLeast (fun _ => True) 1 ∧
          ∀ i, i < n → ∀ Y, TLe (entry M G₀ i) Y → J Y = degree (join P R) →
            ρ.overlap (d.persistent J P C Y) n)

theorem prefix_law (d : Design M) (a : rectangles J P Q) :
    ∃ c, TLe Q c ∧ ∀ B, TLe c B → ∀ C, TLe C B → d.PrefixLaw J P C B := by
  obtain ⟨b,h,r⟩ := a
  refine ⟨b,h,fun B e C p => ?_⟩
  obtain ⟨k,t⟩ := r B e
  refine ⟨k,t.mono ?_⟩
  rintro R ⟨u,w⟩
  refine ⟨u,fun T e => ?_⟩
  obtain ⟨X,Z,G₀,D₀,v⟩ := w T e
  have y i := (v.1.1 i).1
  refine ⟨X,Z,G₀,D₀,v,fun i j => root_same ((y i).2.1.trans (y j).2.1.symm) P,fun n s => ?_⟩
  refine ⟨fun j => ?_,d.prior G₀ R s,rfl,Mixture.probability _,?_⟩
  · apply CoversAt.mono (A:=rootField J P (entry M G₀ 0)) (fun _ _ e => e 0 s)
    exact covers_point (fun _ _ z => z _ ⟨u,(y 0).2.1⟩) j
  intro i l Y g z
  exact d.prior_overlap s l (refl _) (p.trans (y i).1) g
    ((y i).2.1.trans z.symm) ⟨u,(y i).2.1⟩

def LocalChart (d : Design M) (J : Real M → M.obj) (P B : Real M) :=
  (∀ X, TLe B X → StableLabel J X) ∧
  ∀ X R, TLe B X → Root J P X R → d.Alphabet X R ∧ d.Marginals X R

/-- One cutoff for the ordinary-map composition, supporting both the
unconditional prefix statement and the directed transfer. The general
field and its initial uniform widths are fixed before B. -/
theorem ordinary_upper (d : Design M) {K L : Real M → M.obj} (ad : AD M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (law : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧ ∀ Q A₀, ∃ C,
        TLe A₀ C ∧ TLe Q C ∧ High J P C ∧
        (∀ B, TLe C B → d.PrefixLaw J P C B) ∧
        (∀ B, TLe C B → d.LocalChart J P B →
          d.UpperLaw J (rootField J P) (fun R _ => R) (fun _ => 1) P C B Q) ∧
        ∀ F μ w₀, Coded F → (∀ x y, degree x = degree y → Same (F x) (F y)) →
          Sampler μ → Inside w₀ → ∀ B, TLe C B → d.LocalChart J P B →
          (∀ X, TLe B X → StableAt F X) → Available J F μ w₀ P B →
          d.UpperLaw J F μ w₀ P C B Q := by
  obtain ⟨J,g,a,h,y,z⟩ := ordinary_degree_rectangles ad field l v law
  refine ⟨J,g,a,h,y,fun Q A₀ => ?_⟩
  obtain ⟨H,b,rfl⟩ := (degree_graph_iff K).mp field
  have eq : J = composed M H L := by
    funext X
    obtain ⟨Y,u⟩ := l.2.1 X
    exact (a X Y u).trans (congrArg (IU823FO.read M H) u.symm)
  obtain ⟨b₀,f,r⟩ := d.prefix_law (z Q).1
  obtain ⟨b₁,t⟩ := (z Q).2
  obtain ⟨C,u,x⟩ := high_exists ad b v (law.translated field) (join A₀ (join b₀ b₁))
  rw [←eq] at x
  have o := (join_r _ _).trans u
  have q := (join_l _ _).trans o
  have p := (join_r _ _).trans o
  have low B (e : TLe C B) X (w : TLe B X) := t X (p.trans (e.trans w))
  refine ⟨C,(join_l _ _).trans u,f.trans q,x,?_,?_,?_⟩
  · exact fun B e => r B (q.trans e) C e
  · exact fun B e o => root_law ad g h x e (low B e) o.1 o.2
  exact fun _ _ _ c f s t B e o z u =>
    upper_law ad g c f s t x e (low B e) (fun X i => ⟨o.1 X i,z X i⟩) o.2 u
end Design

end Directed
