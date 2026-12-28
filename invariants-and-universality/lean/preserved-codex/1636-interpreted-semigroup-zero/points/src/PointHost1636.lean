import PointLaws1636

/-! Recode an arbitrary internal semigroup into the nominal point
interface on the support where its presentation and injection are valid.
Outside that support its carrier is empty. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

def ImagePoint {V : Ultra A} (X J x : Obj V) := ∃ a ∈ X, Edge J a x

def ImageMul {V : Ultra A} (G J x y z : Obj V) :=
  ∃ a b c, Edge J a x ∧ Edge J b y ∧ App G a b c ∧ Edge J c z

def Presented {V : Ultra A} (X G J : Obj V) :=
  Binary X G ∧ SemigroupReduct X G G ∧ Inj J X (card V lam)

theorem SectionName.image_mul {G J X Y Z : ∀ V : Ultra A, Obj V}
    (g : SectionName G) (j : SectionName J) (x : SectionName X) (y : SectionName Y)
    (z : SectionName Z) : Local (fun V => ImageMul (G V) (J V) (X V) (Y V) (Z V)) := by
  unfold ImageMul
  exact Local.ex fun a => Local.ex fun b => Local.ex fun c =>
    (j.edge (raw a) x).and ((j.edge (raw b) y).and
      ((g.app (raw a) (raw b) (raw c)).and (j.edge (raw c) z)))

theorem SectionName.presented (x g j : Name A) :
    Local (fun V => Presented (obj V x) (obj V g) (obj V j)) :=
  ((raw x).binary (raw g)).and ((semigroup_class x g g).and
    ((raw j).injective (raw x) (at_card lam)))

structure CodedSemi (M : Hosts.Semi A) (p : A) (X G J : Name A) : Prop where
  legal : ∀ V : Ultra A, V.holds p → Presented (obj V X) (obj V G) (obj V J)
  carrier : ∀ (V : Ultra A) x, V.holds (M.carrier x) ↔
    V.holds p ∧ ImagePoint (obj V X) (obj V J) (pt V x)
  mul : ∀ (V : Ultra A) x y, V.holds (M.carrier x) → V.holds (M.carrier y) →
    ImageMul (obj V G) (obj V J) (pt V x) (pt V y) (pt V (M.mul x y))

theorem code_host (p : A) (X G J : Name A)
    (h : ∀ V : Ultra A, V.holds p → Presented (obj V X) (obj V G) (obj V J)) :
    ∃ M, CodedSemi M p X G J := by
  have c (x : Hosts.Point A) : Local (fun V => V.holds p ∧
      ImagePoint (obj V X) (obj V J) (pt V x)) := by
    unfold ImagePoint pt
    open SectionName in
      exact Local.and ⟨p,fun _ => Iff.rfl⟩ (Local.ex fun a =>
        ((raw a).belongs (raw X)).and ((raw J).edge (raw a) (raw (addr x))))
  unfold Local at c
  choose m em using c
  have op (x y : Hosts.Point A) : ∃ z : Hosts.Point A,
      ∀ V : Ultra A, V.holds (m x) → V.holds (m y) →
        ImageMul (obj V G) (obj V J) (pt V x) (pt V y) (pt V z) := by
    let S (V : Ultra A) (v : Obj V) := ImageMul (obj V G) (obj V J) (pt V x) (pt V y) v
    obtain ⟨w,hw⟩ := Local.select (S := S) (fun v =>
      (SectionName.raw G).image_mul (.raw J) (.raw _) (.raw _) (.raw v))
    obtain ⟨z,hz⟩ := local_address w
    refine ⟨z,fun V hx hy => ?_⟩
    obtain ⟨q,a,ha,ea⟩ := (em x V).mpr hx
    obtain ⟨_,b,hb,eb⟩ := (em y V).mpr hy
    obtain ⟨g,_,j⟩ := h V q
    obtain ⟨u,hu,eu⟩ := Arr.value g ((pair_iff V ..).mpr ⟨ha,hb⟩)
    obtain ⟨v,_,ev⟩ := j.1.value hu
    have step := hw V ⟨v,a,b,u,ea,eb,eu,ev⟩
    obtain ⟨d,f,k,ed,ef,ek,ew⟩ := step
    have eq : obj V w = pt V z := (eq_obj V).mpr (V.up hz (j.1.bounds ew).2)
    rw [← eq]
    exact ⟨d,f,k,ed,ef,ek,ew⟩
  choose f hf using op
  exact ⟨⟨m,f⟩,h,fun V x => (em x V).symm,fun V x y => hf x y V⟩
end IU.Model1636.Extension
