import IU11121RowsSeparatedFibres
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

theorem SmallAntichains.reflect [Countable V.obj] (small : SmallAntichains P)
    (gen : Generic O G₀) (sm : (extension P gen).AtMost
      (check P gen I) (check P gen V.omegaOne)) : V.AtMost I V.omegaOne := by
  have cw : V.InfiniteCard V.omegaOne := next_inf ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  obtain ⟨a,ma,inj⟩ := sm
  obtain ⟨τ,rfl⟩ := as_name gen a
  obtain ⟨p,gp,inv⟩ := inverse_condition P gen (τ := τ) (reverse_graph ma inj)
  obtain ⟨r,hr⟩ := V.relate V.omegaOne I (push P.carrier (push P.edges (push p (V.env τ))))
    (fun z => ∃ d, Possible V (z 2) (z 3) (z 4) (z 5) (z 1) (z 0) d)
    (D.some (dPossible V 6 7 8 9 2 1 0))
  apply cover_bound (r := r) cw (V.refl_bound V.omegaOne)
  · intro i mi
    obtain ⟨my,e⟩ := ma.2 (check P gen i) ((old_iff P gen _ _).mpr mi)
    obtain ⟨y,hy,eq⟩ := (old_members P gen _ _).mp my
    have e' : (extension P gen).atPair (gen.name τ) (check P gen i) (check P gen y) :=
      Eq.ndrec (motive := fun z => (extension P gen).atPair (gen.name τ) (check P gen i) z) e eq.symm
    obtain ⟨d,_,hd⟩ := (possible_truth P gen gp).mpr e'
    exact ⟨y,hy,(hr.2 _ _ hy mi).mpr ⟨d,hd⟩⟩
  intro y my T ht
  obtain ⟨u,hu⟩ := V.relate T P.carrier
    (push P.carrier (push P.edges (push p (push τ (V.env y)))))
    (fun z => Possible V (z 2) (z 3) (z 4) (z 5) (z 0) (z 6) (z 1))
    (dPossible V 5 6 7 8 0 9 1)

  apply small.separated hu
  · intro i h
    obtain ⟨mi,hit⟩ := (ht i).mp h
    obtain ⟨d,hd⟩ := (hr.2 _ _ my mi).mp hit
    exact ⟨d,hd.1,hd⟩
  intro i j l m t _ _ il jm tl tm
  change Possible V P.carrier P.edges p τ i y l at il
  change Possible V P.carrier P.edges p τ j y m at jm
  obtain ⟨G,h,gt⟩ := generate O tl.1
  have gh := h.weaker _ gt _ (tl.trans ((P.edge _ _).mp il.2.choose_spec.2.1))
  apply (ground_change P h).inject
  exact inv h gh _ _ _ ((possible_truth P h gh).mp ⟨_,gt,il.stronger P tl⟩)
    ((possible_truth P h gh).mp ⟨_,gt,jm.stronger P tm⟩)

theorem iteration_omegaTwo [Countable V.obj] (gch : V.GCH)
    {it : MeasuredIteration V Z V.omegaTwo} (gen : Generic it.order G₀) :
    check it.presentation gen V.omegaTwo = (extension it.presentation gen).omegaTwo := by
  let W := extension it.presentation gen
  let j := check it.presentation gen
  have bc := ground_change it.presentation gen
  have n1 := V.laws.omegaTwo_spec
  have n2 := W.laws.omegaTwo_spec
  have ord := old_ordinal it.presentation gen n1.1.1
  have big : ¬ W.AtMost (j V.omegaTwo) W.omegaOne := by
    intro h
    rw [← iteration_omegaOne gen] at h
    exact smaller n1.1 n1.2.1 ((measured_chain_condition gch it).reflect gen h)
  have small (x) (mx : W.mem x (j V.omegaTwo)) : W.AtMost x W.omegaOne := by
    obtain ⟨y,my,rfl⟩ := (bc.members _ _).mp mx
    rw [← iteration_omegaOne gen]
    exact bc.bound (below_next n1 (next_inf ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec) my)
  rcases ord_compare ord n2.1.1 with s|m
  · rcases ord_compare n2.1.1 ord with t|k
    · exact W.laws.ext _ _ fun i => ⟨t i,s i⟩
    exact (smaller n2.1 n2.2.1 (small _ k)).elim
  exact (big (below_next n2 (next_inf ⟨W.omega_card,.inl rfl⟩ W.laws.omegaOne_spec) m)).elim

end
end IU11121.Spectra.FreshRows
