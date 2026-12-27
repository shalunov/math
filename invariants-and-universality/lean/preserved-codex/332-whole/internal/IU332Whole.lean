import IU332Lists
import IU332Walk
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

/-! Internal reading of Canonical-Equivalences.tex, lines 380–388 and 442–455.
All function graphs, sets, vertices and lengths here belong to the given model. -/

def Below (M : Model.{u}) (g F : M.obj) :=
  ∀ y, M.mem y F → ∃ s, X M s ∧ read M g s = y

def Coloring (M : Model.{u}) (Y Z C : M.obj) :=
  On M (Families M Y) C ∧ (∀ F, Unordered M Y F → M.mem (read M C F) Z) ∧
  (∃ L, Lift M Y Z C L) ∧
  ∀ g, Emb M (XS M) Y g → ∀ z, M.mem z Z →
    ∃ F, Unordered M Y F ∧ Below M g F ∧ read M C F = z

def Composite (M : Model.{u}) (Y Z C π : M.obj) :=
  ∃ D, Coloring M Y Z D ∧
    ∀ F, Unordered M Y F → read M D F = read M π (read M C F)

variable {Y Z C h π : M.obj}

theorem postcompose (c : Coloring M Y (Cantor M) C) (sur : Onto M (Cantor M) Z π) :
    Composite M Y Z C π := by
  obtain ⟨D,on,eq⟩ := map_exists (Families M Y) (f:=fun F => read M π (read M C F)) (by fo)
  have valD (F) (u : Unordered M Y F) := eq F ((memFam _ _).mpr u)
  have ran (F) (u : Unordered M Y F) : M.mem (read M D F) Z := by
    rw [valD F u]
    exact sur.2.1 _ (c.2.1 _ u)
  refine ⟨D,⟨on,ran,lift_exists ran,?_⟩,valD⟩
  intro g hg z hz
  obtain ⟨r,hr,e⟩ := sur.2.2 z hz
  obtain ⟨F,u,b,col⟩ := c.2.2.2 g hg r hr
  exact ⟨F,u,b,by rw [valD F u,col,e]⟩

/-- The readout uses precisely the internal path components of odd size
2n+3 in the fixed comparability graph. The same subcopy works for every r. -/
def GraphReading (M : Model.{u}) (Y h C : M.obj) :=
  (∀ x y, M.mem x Y → M.mem y Y → (Edge M h x y ↔ Edge M h y x)) ∧
  (∀ F, Unordered M Y F → ∀ n : N M, M.mem n.v (read M C F) ↔
    ∃ x, M.mem x F ∧ Size M (Path M h F x) (S (S (S (ev n))))) ∧
  ∀ g, Emb M (XS M) Y g →
    ∃ a sectionMap, Induced M Y h g a ∧ On M (Cantor M) sectionMap ∧
      ∀ r, M.mem r (Cantor M) →
        let F := read M sectionMap r
        F = rows M Y a r ∧ Unordered M Y F ∧ Below M a F ∧ Below M g F ∧ read M C F = r

theorem graph_reading (ad : AD M) (host : Host M Y h) :
    ∃ C, Coloring M Y (Cantor M) C ∧ GraphReading M Y h C := by
  obtain ⟨c,on,eq⟩ := map_exists (Families M Y) (f:=color M h)
    (vColor (V.const h) (V.root _))
  have color_eq (F) (u : Unordered M Y F) := eq F ((memFam _ _).mpr u)
  have ran (F) (u : Unordered M Y F) : M.mem (read M c F) (Cantor M) := by
    rw [color_eq F u]
    exact color_real _ _
  have graph : GraphReading M Y h c := by
    refine ⟨fun x y hx hy => ⟨edge_symm host hx hy,edge_symm host hy hx⟩,?_,?_⟩
    · intro F u n
      rw [color_eq F u,color_spec,asN_v,and_iff_right n.ok,bit_paths]
    intro g hg
    obtain ⟨a,p⟩ := every_copy ad host hg
    obtain ⟨s,os,es⟩ := map_exists (Cantor M) (f:=rows M Y a)
      (vRows (V.const _) (V.const _) (V.root _))
    refine ⟨a,s,p,os,fun r hr => ?_⟩
    dsimp only
    rw [es _ hr]
    have u := unordered_rows p r
    refine ⟨rfl,u,?_,inside p r,(color_eq _ u).trans (realize p hr)⟩
    intro y hy
    obtain ⟨n,i,_,rfl⟩ := (memRows p _ _).mp hy
    exact ⟨_,chain_X n i,rfl⟩
  refine ⟨c,⟨on,ran,lift_exists ran,?_⟩,graph⟩
  intro g hg r hr
  obtain ⟨_,_,_,_,sec⟩ := graph.2.2 _ hg
  obtain ⟨_,u,_,bg,readback⟩ := sec r hr
  exact ⟨_,u,bg,readback⟩

/-- Countable arity, internal ZF + AD reading. Y is any set equipped
with an injection into HC. The coloring is chosen before the copy.
The compositional conclusion works for every internal surjection. -/
theorem countable_arity_AD (M : Model.{u}) (ad : AD M) (Y h : M.obj) (host : Host M Y h) :
    ∃ C, Coloring M Y (Cantor M) C ∧ GraphReading M Y h C ∧
      (∀ Z π, Onto M (Cantor M) Z π → Composite M Y Z C π) ∧
      ∃ π, Onto M (Cantor M) (XS M) π ∧ Composite M Y (XS M) C π := by
  obtain ⟨c,k,gr⟩ := graph_reading ad host
  obtain ⟨q,s⟩ := cantor_onto_X M
  exact ⟨c,k,gr,fun _ _ e => postcompose k e,q,s,postcompose k s⟩

end IU332AD
