import IU11121RowsCoordinateRenewal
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

variable {R : V.obj}

theorem conditional_name [Countable V.obj] (P : Presentation O) (p : V.obj)
    (total : ∀ G (g : Generic O G), p ∈ G → ∃ y, g.mem y (g.name A))
    (ok : ∀ v x, V.atPair R v x → Forcing.Refines O v p ∧
      ∀ G (g : Generic O G), v ∈ G → g.mem (g.name x) (g.name A))
    (unique : ∀ v x w y z, V.atPair R v x → V.atPair R w y →
      Forcing.Refines O z v → Forcing.Refines O z w → x = y) :
    ∃ n, CompactName V P.carrier A n ∧
      (∀ G (g : Generic O G), p ∈ G → g.mem (g.name n) (g.name A)) ∧
      ∀ v y, V.atPair R v y → ∀ G (g : Generic O G), v ∈ G → g.name n = g.name y := by
  -- A demand may be made only on a strengthening of the current condition.
  let choose : GroundRelation V := fun z u x =>
    (∃ v, V.atPair (z 0) u v ∧ V.atPair (z 1) v x) ∨
      (stageAccept V (z 0) u x (z 2) ∧
        ∀ v y t, V.atPair (z 1) v y → V.atPair (z 0) t u → ¬V.atPair (z 0) t v)
  have dc : InternallyCodedRelation V choose := by
    intro ι u x
    unfold choose
    repeat' first | apply dAccept | apply D.atPair | apply D.neg | apply D.imp | apply D.both |
      apply D.either | apply D.every | apply D.some
  obtain ⟨a,ea⟩ := mix_below P p dc (push P.edges (push R (V.env A))) (by
    intro u up
    by_cases possible : ∃ v x z, V.atPair R v x ∧ Forcing.Refines O z u ∧ Forcing.Refines O z v
    · obtain ⟨v,x,z,h,zu,zv⟩ := possible
      exact ⟨z,zu,x,.inl ⟨v,(P.edge _ _).mpr zv,h⟩⟩
    obtain ⟨G,g,ug⟩ := generate O up.1
    obtain ⟨y,my⟩ := total G g (g.weaker _ ug _ up)
    obtain ⟨x,rfl⟩ := as_name g y
    obtain ⟨w,wg,hit⟩ := member_nearby g my
    obtain ⟨b,_,bu,bw⟩ := g.directed _ ug _ wg
    refine ⟨b,bu,x,.inr ⟨(accepts_iff P bu.1).mpr (fun _ l m => hit _ l (l.weaker _ m _ bw)),?_⟩⟩
    exact fun v y t h tb tv => possible
      ⟨v,y,t,h,((P.edge _ _).mp tb).trans bu,(P.edge _ _).mp tv⟩)
  have mem (G) (g : Generic O G) (m : p ∈ G) : g.mem (g.name a) (g.name A) := by
    obtain ⟨u,ug,x,h,eq⟩ := ea _ g m
    rw [eq]
    rcases h with ⟨v,uv,h⟩|⟨acc,_⟩
    · exact (ok _ _ h).2 _ g (g.weaker _ ug _ ((P.edge _ _).mp uv))
    exact (accepts_iff P (g.valid _ ug)).mp acc G g ug
  obtain ⟨n,cmp,ev⟩ := compact_name P A a
  refine ⟨n,cmp,fun G g m => by rw [ev G g (mem G g m)];exact mem G g m,?_⟩
  intro v y h G g vg
  have pg := g.weaker _ vg _ (ok _ _ h).1
  obtain ⟨u,ug,x,k,eq⟩ := ea _ g pg
  obtain ⟨z,_,zu,zv⟩ := g.directed _ ug _ vg
  rw [ev _ g (mem _ g pg),eq]
  rcases k with ⟨w,uw,m⟩|⟨_,miss⟩
  · exact congrArg g.name (unique _ _ _ _ _ m h (zu.trans ((P.edge _ _).mp uw)) zv)
  exact (miss _ _ _ h ((P.edge _ _).mpr zu) ((P.edge _ _).mpr zv)).elim

end
end IU11121.Spectra.FreshRows
