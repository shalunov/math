import IU11121RowsStageSemantics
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


variable {st : V.obj → Forcing.Stage V.toSets}
  {J₀ C₀ E₀ A₀ R₀ B₀ : V.obj}

open IU16410.CohenRealization

theorem table_value_in_hull (tr : V.isTrans H) (m : V.mem X H) (h : V.atPair X i x) :
    V.mem x H := by
  have u := tr _ m _ h
  have v := tr _ u _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact tr _ v _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))

variable (tab : StageTable V st J₀ C₀ E₀ A₀ R₀)
include tab

theorem table_name_set :
    ∃ B₀, ∀ i, V.mem i J₀ → ∀ a, ∃ n, V.mem n B₀ ∧
      ∀ G (g : Generic (st i).forcing G),
        g.mem (g.name a) (g.name (st i).carrier) → g.name n = g.name a := by
  obtain ⟨H,tr,m⟩ := ground_transitive_cover V (V.pair C₀ A₀)
  obtain ⟨T,hT⟩ := V.cartesian H H
  have hC := tr _ m _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  have hA := tr _ m _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  refine ⟨V.power T,fun i hi a => ?_⟩
  let P := tab.code i hi
  have mC : V.mem P.carrier H := table_value_in_hull tr hC ((tab.conditions i hi _).mpr rfl)
  have mA := table_value_in_hull tr hA ((tab.carrier i hi _).mpr rfl)
  obtain ⟨S,hS⟩ := V.cartesian H P.carrier
  obtain ⟨n,hn,eq⟩ := name_slice P H a hS
  refine ⟨n,(V.laws.power_spec _ _).mpr ?_,fun G g h => ?_⟩
  · intro z hz
    obtain ⟨u,v,mu,mv,rfl⟩ := (hS _).mp ((V.laws.power_spec _ _).mp hn _ hz)
    exact (product_entry hT _ _).mpr ⟨mu,tr _ mC _ mv⟩
  refine extensional P g _ _ fun z => (eq G g z).trans (and_iff_left_of_imp fun mz => ?_)
  obtain ⟨u,p,hp,hu,e⟩ := (g.members _ _).mp h
  rw [← e] at mz
  obtain ⟨v,q,hq,hv,ev⟩ := (g.members _ _).mp mz
  have mu := trans_child (R := (st i).forcing) tr mA (p := p) ⟨p,self (g.valid _ hp),hu⟩
  exact ⟨v,trans_child (R := (st i).forcing) tr mu (p := q) ⟨q,self (g.valid _ hq),hv⟩,ev⟩

theorem present_segment [Countable V.obj] (B₀ : V.obj) :
    Nonempty (Presentation (V := V) (smallSegment V st J₀ B₀)) := by
  obtain ⟨T,hT⟩ := V.cartesian J₀ B₀
  obtain ⟨X,cut⟩ := V.cut (V.power T)
    (push J₀ (push C₀ (push E₀ (push A₀ (push B₀ (V.env V.omega)))))) _
    (dInSegment V 1 2 3 4 5 6 0)
  have val (p) : V.mem p X ↔ (smallSegment V st J₀ B₀).valid p := by
    refine (cut p).trans (Iff.trans ?_ (segment_valid_iff tab))
    refine and_iff_right_of_imp ?_
    rintro ⟨⟨s,sub,_,mp⟩,_⟩
    apply (V.laws.power_spec _ _).mpr
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mp.1 z hz
    exact (product_entry hT _ _).mpr ⟨sub _ hi,(mp.2 _ hi).1⟩
  obtain ⟨Y,ed⟩ := V.relate X X (push J₀ (push E₀ (V.env R₀))) (fun z =>
    extendsSegment V (z 2) (z 3) (z 4) (z 0) (z 1)) (dExtendsSegment V 5 6 7 0 1)
  refine ⟨X,Y,val,?_⟩
  intro p q
  constructor
  · intro m
    obtain ⟨u,v,hu,hv,e⟩ := ed.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    have hp := (val _).mp hu
    have hq := (val _).mp hv
    exact ⟨hp,hq,(segment_refinement_iff tab hp hq).mp ((ed.2 _ _ hu hv).mp m)⟩
  · rintro ⟨hp,hq,l⟩
    exact (ed.2 _ _ ((val _).mpr hp) ((val _).mpr hq)).mpr
      ((segment_refinement_iff tab hp hq).mpr l)

end
end IU11121.Spectra.FreshRows
