import IU11121RowsLabelRenewal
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

def AllAbove (V : ZFCModel.{0}) (p x : V.obj) :=
  ∀ s v, V.atPair p s v → V.sub x s

theorem above_iff (tr : InternalTree.Tree V.toSets κ Φ N p T r) :
    AllAbove V p x ↔ V.sub x r := by
  obtain ⟨_,mp⟩ := tr.1
  exact ⟨fun h => h _ _ (mp.2 _ tr.2.1).2,
    fun h _ _ t => join_sub (V:=V) h (tr.2.2 _ (pair_domain mp t).1).1⟩

theorem AllAbove.strengthen (a : AllAbove V p x) (h : InternalTree.Refines V.toSets q p) :
    AllAbove V q x := by
  intro s v sv
  obtain ⟨t,m⟩ := (h s ⟨v,sv⟩).1
  exact a _ _ m

theorem AllAbove.exclusive (c : InternalTree.Condition V.toSets κ Φ N p)
    (u : AllAbove V p x) (v : AllAbove V p y) (cl : StemClash V x y) : False := by
  obtain ⟨T,r,tr,_⟩ := c
  obtain ⟨_,_,⟨_,mr⟩,_⟩ := labelled tr tr.2.1
  obtain ⟨i,b,a,xb,ya,ne⟩ := cl
  exact ne ((map_at mr ((above_iff tr).mp u _ xb)).symm.trans
    (map_at mr ((above_iff tr).mp v _ ya)))

theorem UniversalCode.aboveC (i j : Nat) :
    UniversalCode (fun M z => AllAbove M (z i) (z j)) := by
  unfold AllAbove
  univTree11121

def SeesStem (d : MeasuredIteration V Z J) (book : ScaleBook d) (p i x : V.obj) :=
  ∃ mi : V.mem i J, Dom V.toSets p i ∧ ∀ u, Forcing.Prefix V.toSets p i u →
    ∀ G (g : Generic (d.stages i).forcing G), u ∈ G →
      AllAbove (extension (book.table.code i mi) g) (g.name (V.app p i))
        (check (book.table.code i mi) g x)

theorem SeesStem.strengthen (a : SeesStem D₀ book p i x)
    (h : Forcing.Refines D₀.order q p) : SeesStem D₀ book q i x := by
  obtain ⟨mi,dp,r⟩ := a
  obtain ⟨v,pv⟩ := prefix_exists V p i
  obtain ⟨b,t,c⟩ := book.complete i mi
  refine ⟨mi,h.2.2.1 _ dp,?_⟩
  intro u pu G g ug
  have le := h.2.2.2 i mi u v pu pv
  have above := r _ pv G g (g.weaker _ ug _ le.1)
  let W := extension (book.table.code i mi) g
  have ref := (edge_equiv W (g.name (D₀.stages i).relation) _ _).mp (le.2 dp G g ug)
  exact above.strengthen (((book.correct i mi b t c _ g).2.2 _ _).mp ref).2.2

end
end IU11121.Spectra.FreshRows
