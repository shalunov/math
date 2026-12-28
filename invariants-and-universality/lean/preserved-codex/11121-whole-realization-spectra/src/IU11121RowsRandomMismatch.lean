import IU11121RowsRandomEntry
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

theorem random_mismatch (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets .random Φ N p) (ok : V.Map y V.omega V.two) :
    ∃ q, InternalTree.Condition V.toSets .random Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      ∃ i w, V.mem i V.omega ∧ RootValue V q i w ∧ V.app w V.empty ≠ V.app y i := by
  obtain ⟨T,r,tr,nn,mass⟩ := cp
  obtain ⟨k,nr⟩ := labelled tr tr.2.1
  let l : Iℕ V := ⟨k,nr.1⟩
  obtain ⟨J,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨Y,b,c,d,ν,Q⟩ := Data.for_bits V J
  obtain ⟨m,pm,sus⟩ := positive_mass tr.2.1 mass 1
  rw [one_mul] at sus
  obtain ⟨z,wz⟩ := low_set 1 m
  obtain ⟨S,ma,le,_,read⟩ := tape_law std sc tr sq Q pm wz sus
  have pa : IU11121.Positive V.toSets b ν S :=
    ⟨ma,fun eq => weight_pos ProductSpace.N.one_pos pm wz (empty_bound (by rwa [eq] at le))⟩
  obtain ⟨a,aa,ia,ea⟩ := axis_map std sq V.laws.infinity.1.1
  obtain ⟨f,mf,inj,ef⟩ := shift_stream std l
  obtain ⟨h,mh,eh⟩ := IU11122.compose_internal mf aa
  have ih : V.InjOn h V.omega := by
    intro i j mi mj e
    rw [eh _ mi,eh _ mj] at e
    exact inj _ _ mi mj (ia _ _ (mf.2 _ mi).1 (mf.2 _ mj).1 e)
  obtain ⟨v,_,ev⟩ := IU11122.compose_internal mf ok
  obtain ⟨i,B,mi,pb,sub,no⟩ := positive_mismatch std Q pa mh ih v
  let j : Iℕ V := ⟨i,mi⟩
  let t := j+l
  have off : ¬V.mem t.val k :=
    fun e => (not_lt_of_ge (show l ≤ t from le_add_of_nonneg_left (ProductSpace.N.nonneg j)))
      (ProductSpace.N.lt.mpr e)
  obtain ⟨q,U,u,cq,qp,tq,all⟩ := positive_thinning std sc tr nn sq Q pb
    (fun x mx => ((read _).mp (sub _ mx)).2)
  obtain ⟨q',U',s,k',rq,cq',tr',_,nd,ll,_⟩ :=
    high_refinement std sc cq (t+1) 0 ProductSpace.N.one_pos
  have mk : V.mem t.val k' := ll _ (ProductSpace.N.lt.mp (plus_incr t ProductSpace.N.one_pos))
  have sy := ((node_map sc nd).2 _ mk).2
  have ms := refined_domain tq tr' rq _ tr'.2.1
  obtain ⟨w,mw,hit⟩ := all _ ms
  have mt := refined_domain tr tq qp _ ms
  obtain ⟨mx,b₀,P,mb,bs,ct⟩ := random_entry sc tr nr mt sy off
  have em : V.mem V.empty V.one := (V.mem_succ _ _).mpr (.inr rfl)
  have eq := map_at ((Q.alg.1 _).mp (Q.sub pb.1 _ mw))
    (hit _ _ _ _ _ _ mb bs ct sy _ _ (mx.2 _ em).2 (V.laws.empty_spec _))
  refine ⟨_,cq',InternalTree.trans _ rq qp,_,_,t.num,(root_value tr').mpr sy,?_⟩
  intro clash
  apply no _ mw
  have ej : V.app f i = t.val := ef j
  rw [eh _ mi,ea _ (mf.2 _ mi).1,ev _ mi,ej]
  exact eq.trans clash


end
end IU11121.Spectra.FreshRows
