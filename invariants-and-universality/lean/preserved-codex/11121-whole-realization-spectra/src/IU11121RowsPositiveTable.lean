import IU11121RowsActualBoard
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

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

def PrefixProgram (book : ScaleBook D₀) (mk : V.mem k J)
    (g : Generic (D₀.stages k).forcing G') (s h τ : V.obj) (X b μ v : (GroundAt book mk g).obj) :=
  let M := GroundAt book mk g
  let a := fromGround book mk g
  M.Map v M.omega b ∧ ∀ S, IU11121.Positive M.toSets b μ S →
    ∃ H, M.sub H S ∧ IU11121.Positive M.toSets b μ H ∧
    ∃ G, ∃ gen : Generic D₀.order G, s ∈ G ∧ PrefixFilter D₀ G k = G' ∧
    ∃ l : M.obj → (FinalModel gen).obj, BaseChange M (FinalModel gen) l ∧
      (∀ x, l (a x) = finalMap gen x) ∧
      AtFilter (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
        (finalMap gen k) (l (filterObj (book.table.code k mk) g)) ∧
      ∃ z, ∃ pt : WindowPoint M (FinalModel gen) l M.omega H z,
        (∀ x, M.mem x H → M.mem x X) ∧
        ∀ n, V.mem n V.omega → ReadsAt pt (fun w => M.mem w (M.app v (a n)))
          (gen.mem (finalMap gen (V.app h n)) (gen.name τ))

theorem CompiledBits.program (bits : CompiledBits D₀ book s h τ I B C R T Q)
    (alph : StemAlphabet V B) (fin : ∀ x, V.mem x B → FiniteSet V x)
    (cells : CellAlphabet V C) (std : StandardApp V) (mk : V.mem k J)
    (g : Generic (D₀.stages k).forcing G') (pu : Forcing.Prefix V.toSets s k u) (gu : u ∈ G')
    {X b c d μ : (GroundAt book mk g).obj}
    (law : Data (GroundAt book mk g) (GroundAt book mk g).omega X b c d μ) :
    ∃ v, PrefixProgram book mk g s h τ X b μ v := by
  obtain ⟨E,eq⟩ := difference V.laws I k
  have se : V.sub E I := fun _ m => ((eq _).mp m).1
  have ear (i) (m : V.mem i I) (no : ¬V.mem i E) : V.mem i k :=
    Classical.byContradiction fun e => no ((eq _).mpr ⟨m,e⟩)
  have later (i) (m : V.mem i E) : V.mem k i ∨ k = i := by
    have ne := ((eq _).mp m).2
    rcases D₀.ord.2.2 _ _ mk (bits.sub _ (se _ m)) with e|e|e
    · exact .inr e
    · exact .inl e
    exact False.elim (ne e)
  obtain ⟨K,pair⟩ := V.cartesian V.omega V.omega
  obtain ⟨b₀,a₀,A,trial,run⟩ := bits.realize mk std pair se later pu
  let M := GroundAt book mk g
  let a := fromGround book mk g
  have bc : BaseChange V M a := ground_change _ _
  have norm : StandardApp M := normalized _ _
  have inp := bits.input alph fin cells se trial
  have inp' := inp.lift bc
  rw [bc.omega] at inp'
  obtain ⟨F,past⟩ := static_board norm (filterObj (book.table.code k mk) g)
    (a book.conditions) (a J) (a I) (a B)
  obtain ⟨f,h₀,v,S,U,read,shield⟩ := inp'.compile norm law F
  refine ⟨v,read.post.1,?_⟩
  intro Y pos
  obtain ⟨H,sub,cl,ph,win⟩ := shield.lusin norm law pos
  obtain ⟨G,gen,gs,ge,l,bl,gr,hf,z,close,dec,post⟩ := run G' g gu law ph
  have board := linked_board gen book mk g ge inp ear F past l bl gr hf z dec
  have pt : WindowPoint M (FinalModel gen) l M.omega H z := by
    refine ⟨bl,fun _ m => (law.alg.1 _).mp (law.sub ph.1 _ m),?_,?_⟩
    · rw [bl.omega];exact close.1
    rw [bl.omega];exact close.2
  have ctx : ReadContext pt X b c d μ := ⟨norm,law,M.refl_bound _,cl,law.sub ph.1⟩
  refine ⟨H,sub,ph,G,gen,gs,ge,l,bl,gr,hf,z,pt,law.sub ph.1,?_⟩
  intro n mn
  have t := read.readback win ctx (normalized _ _) board ((bc.nat _).mpr mn)
  simp only [a,gr] at t
  exact t.congr (fun _ _ => Iff.rfl) (post _ mn).symm

end
end IU11121.Spectra.FreshRows
