import IU11121RowsReplyPrediction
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

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

variable {D' Y' F' y' r' S' : W.obj}

variable {names : ReplyNames V}

variable [Countable V.obj] {ei : V.mem i V.omegaTwo}
  {pre : Generic (it.stages i).forcing G'}
  {l' : (GroundAt book' ei pre).obj → (FinalModel gi).obj}
  {z' : (FinalModel gi).obj}

variable {h₄ E₄ S₄ H₄ Y₄ b₄ c₄ g₄ μ₄ a₄ v₄ t₄ u₄ D₄ y₄ : (GroundAt book' ei pre).obj}

theorem TargetBits.predict (bits : TargetBits it book' names i s h τ I B C R T Q)
    (std : StandardApp V) (rnd : V.mem i Z)
    (pu : Forcing.Prefix V.toSets s i u) (gu : u ∈ G')
    (law : Data (GroundAt book' ei pre) (GroundAt book' ei pre).omega Y₄ b₄ c₄ g₄ μ₄)
    (oa : (GroundAt book' ei pre).Onto a₄ (GroundAt book' ei pre).omega c₄) :
    ∃ S h E v t, ReplyPrediction book' ei pre names Y₄ b₄ c₄ μ₄ a₄ S h E v t := by
  obtain ⟨E,eq⟩ := difference V.laws I i
  have act := (eq _).mpr ⟨bits.active,not_self V i⟩
  have se : V.sub E I := fun _ m => ((eq _).mp m).1
  have dom (j) (m : V.mem j E) := (bits.bits.dom _).mpr (se _ m)
  have ear (j) (m : V.mem j I) (no : ¬V.mem j E) : V.mem j i :=
    Classical.byContradiction fun e => no ((eq _).mpr ⟨m,e⟩)
  have later (j) (m : V.mem j E) : V.mem i j ∨ i = j := by
    rcases it.ord.2.2 _ _ ei (bits.bits.sub _ (se _ m)) with e|e|e
    · exact .inr e
    · exact .inl e
    exact False.elim (((eq _).mp m).2 e)
  obtain ⟨K,pair⟩ := V.cartesian V.omega V.omega
  obtain ⟨b₀,a₀,A,trial,run⟩ := packed_realization book' ei std
    (ZFCModel.trans (sub_bound se) bits.bits.small) pair later bits.valid dom pu
  let M := GroundAt book' ei pre
  let a := fromGround book' ei pre
  have bc : BaseChange V M a := ground_change _ _
  have norm : StandardApp M := normalized _ _
  obtain ⟨u',pu',_,old⟩ := bits.valid.1.2 i ei
  obtain rfl := unique_prefix V.laws pu pu'
  obtain ⟨S,h',E',ps,plan,sp,es⟩ :=
    stage_plan book' ei pre rnd (old (dom _ act) _ pre gu) pair trial act law
  have inp := bits.bits.input bits.alph bits.fin bits.cells se trial
  have inp' := inp.lift bc
  rw [bc.omega] at inp'
  obtain ⟨F,past⟩ := static_board norm (filterObj (book'.table.code i ei) pre)
    (a book'.conditions) (a V.omegaTwo) (a I) (a B)
  obtain ⟨f,h₀,v,D,U,read,shield⟩ := inp'.compile norm law F
  obtain ⟨J,js,cl,pj,win⟩ := shield.lusin norm law ps
  obtain ⟨t,out⟩ := match_outputs norm law oa (law.sub pj.1) win.post
  refine ⟨J,h',E',v,t,pj,cl,sp,es,out,?_⟩
  intro H hj ph
  obtain ⟨G,gen,gs,ge,l,bl,gr,hf,z,close,hits⟩ := run G' pre gu law ph
  let W := FinalModel gen
  have bw : BaseChange V W (finalMap gen) := ground_change _ _
  have inside : ContainsFilter V W (finalMap gen) G (finalFilter gen) := filter_mem _ _
  have pt : WindowPoint M W l M.omega H z := by
    refine ⟨bl,fun _ m => (law.alg.1 _).mp (law.sub ph.1 _ m),?_,?_⟩
    · rw [bl.omega];exact close.1
    rw [bl.omega];exact close.2
  obtain ⟨ans,target⟩ := bits.read gen gs
  obtain ⟨x,mx,probe,readx,new⟩ := plan.project gen ge gs (dom _ act) trial act target l gr pt
    (join_sub (V:=M) hj js) (hits _ ((bw.mem _ _).mpr act))
  have pJ := pt.enlarge hj (fun _ m => (law.alg.1 _).mp (law.sub pj.1 _ m))
  have dec := bits.bits.decode gen gs se trial pair bw (normalized _ _) inside
    (bw.omega.symm ▸ close.1) hits
  have board := linked_board gen book' ei pre ge inp ear F past l bl gr hf z dec
  have ctx : ReadContext pJ Y₄ b₄ c₄ g₄ μ₄ := ⟨norm,law,M.refl_bound _,cl,law.sub pj.1⟩
  refine ⟨G,gen,ge,ans,l,gr,z,pt,pJ,x,mx,probe,new,?_⟩
  intro j mj
  obtain ⟨n,mn,rfl⟩ := bc.naturals mj
  have rd := read.readback win ctx (normalized _ _) board ((bc.nat _).mpr mn)
  simp only [a,gr] at rd
  have ev := bits.posted gen gs bw _ mn
  refine rd.congr (fun _ _ => Iff.rfl) (ev.trans ?_)
  rw [readx,gr]

end
end IU11121.Spectra.FreshRows
