import IU11121RowsNamedWords
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def WordTree (V : ZFCModel.{0}) (N A : V.obj) :=
  ∀ w i v, V.mem w A → V.mem i V.omega → DigitWord V N i v → V.sub v w → V.mem v A

def HeavyTree (V : ZFCModel.{0}) (N e f A : V.obj) :=
  WordTree V N A ∧ ∀ a X, V.mem a V.omega → V.sub e a → DigitBox V N a e f X →
    ∃ Y, V.sub Y X ∧ V.sub Y A ∧ number V X ≤ 2 * number V Y

theorem BaseChange.box (h : BaseChange V W ι)
    (mn : V.Map N V.omega V.omega) (ma : V.mem a V.omega) (ea : V.sub e a)
    (df : DigitWord V N e f) (box : DigitBox V N a e f X) :
    DigitBox W (ι N) (ι a) (ι e) (ι f) (ι X) := by
  intro u
  constructor
  · intro m
    obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp m
    obtain ⟨mapx,digits,agree⟩ := (box _).mp mx
    obtain ⟨mu,du⟩ := h.word mn (V.omega_ord.1 _ ma) ⟨mapx,digits⟩
    refine ⟨mu,du,?_⟩
    intro j mj
    obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp mj
    rw [h.app mapx (ea _ mi),h.app df.1 mi,agree _ mi]
  rintro ⟨mu,du,eq⟩
  obtain ⟨x,dx,rfl⟩ := h.word_down mn ma ⟨mu,du⟩
  apply (h.mem _ _).mpr
  refine (box _).mpr ⟨dx.1,dx.2,?_⟩
  intro i mi
  have e' := eq _ ((h.mem _ _).mpr mi)
  rw [h.app dx.1 (ea _ mi),h.app df.1 mi] at e'
  exact h.inject e'

def ForcesHeavy (P : Presentation O) (p N e f τ : V.obj) :=
  ∀ G (g : Generic O G), p ∈ G → HeavyTree (extension P g)
    (check P g N) (check P g e) (check P g f) (g.name τ)

theorem table_ample [Countable V.obj] (std : StandardApp V) (sc : Scale V.toSets Φ N)
    {P : Presentation (InternalTree.order V.toSets κ Φ N)}
    (cp : InternalTree.Condition V.toSets κ Φ N p)
    (df : DigitWord V N e f) (heavy : ForcesHeavy P p N e f τ)
    (tab : NameTable P N τ E) : AmpleAt V κ Φ N p E e f := by
  intro a X ma ea box q cq qp
  obtain ⟨G,g,m⟩ := generate (InternalTree.order V.toSets κ Φ N) (p:=q) cq
  have h := ground_change P g
  have ht := heavy G g (g.weaker _ m _ ⟨cq,cp,qp⟩)
  have lifted := h.box sc.2.1 ma ea df box
  obtain ⟨Y,sub,avail,large⟩ := ht.2 _ _ ((h.nat _).mpr ma) ((h.sub _ _).mpr ea) lifted
  obtain ⟨X',box',fin⟩ := digit_box std sc (a:=⟨a,ma⟩) e f
  have eq := V.laws.ext X' X fun _ => (box' _).trans (box _).symm
  subst X'
  obtain ⟨A,sA,rfl⟩ := h.finite_sub sub (fin_sub (h.finite fin) sub)
  refine ⟨A,sA,(h.half fin (fin_sub fin sA)).mp large,?_⟩
  intro x mx
  obtain ⟨mapx,digits,_⟩ := (box _).mp (sA _ mx)
  exact (tab _ _).mpr ⟨cq,a,x,ma,⟨mapx,digits⟩,fun _ l => l,(possible_member P cq).mpr
    ⟨G,g,m,avail _ ((h.mem _ _).mpr mx)⟩⟩

end
end IU11121.Spectra.FreshRows
