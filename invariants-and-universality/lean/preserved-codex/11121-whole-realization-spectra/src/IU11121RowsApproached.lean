import IU11121RowsMatrixLevel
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

theorem approached_matches (sc : Scale V.toSets Φ N)
    (sq : V.Product V.omega V.omega J) (sp : Space V J Z) (sub : V.sub A Z)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (tq : InternalTree.Tree V.toSets κ Φ N q U v)
    (rd : V.Rel U A R (MatchesTape V p T))
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (h : BaseChange V W ι) {F w : W.obj} (mat : GenericMatrix V G₀ W ι F)
    (mq : q ∈ G₀) (mw : W.Map w (ι J) W.two)
    (ap : Approached W (ι J) (ι U) F (ι R) (ι A) w) :
    MatchesTape W (ι p) (ι T) F w := by
  obtain ⟨_,mf⟩ := mat.1
  intro t i n g P y mt₁ tf c a j b eb neg
  obtain ⟨t,mt,rfl⟩ := (h.members _ _).mp mt₁
  obtain ⟨_,_,i,n,g,Q,c₀,nd,_⟩ := tr.2.2 _ mt
  obtain ⟨rfl,rfl,rfl,rfl⟩ := cell_unique (h.cell_up tr mt c₀) c
  obtain ⟨d,md,u,root,eq⟩ := mat.2 _ nd.1
  obtain ⟨mu,_⟩ := root_coordinate sc g₀ mq tq md root
  obtain rfl := (eq.symm.trans (map_at mf a))
  obtain ⟨j,b,e,rfl,rfl⟩ := h.pair_down mu eb
  have mj := V.omega_ord.1 _ (arity_number sc κ nd.1) _ (pair_domain mu e).1
  have bit : V.mem (V.ordered i j) J := (sq _).mpr ⟨_,_,nd.1,mj,rfl⟩
  rw [← h.ordered]
  obtain ⟨s,l,x,ms₁,sf,ml,il,⟨z,sz⟩,mx₁,edge,agree⟩ :=
    ap _ ((h.nat _).mpr nd.1) _ ((h.mem _ _).mpr bit)
  obtain ⟨s,ms,rfl⟩ := (h.members _ _).mp ms₁
  obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mx₁
  obtain ⟨l,_,rfl⟩ := h.naturals ml
  obtain ⟨k,ns⟩ := labelled tq ms
  have lk := (h.mem _ _).mp (pair_domain (h.map (node_map sc ns)) sz).1
  have ik := ((h.sub _ _).mp il)
  let i₀ : Iℕ V := ⟨i,nd.1⟩
  let l₀ : Iℕ V := ⟨l,(h.nat _).mp ml⟩
  let k₀ : Iℕ V := ⟨k,ns.1⟩
  have lt : V.mem i k := ProductSpace.N.lt.mp
    ((show i₀ ≤ l₀ from ProductSpace.N.sub.mpr ik).trans_lt (show l₀ < k₀ from ProductSpace.N.lt.mpr lk))
  obtain ⟨ts,su⟩ := node_in_matrix sc h mf nd ns tf sf lt eq
  have hit := (rd.2 s x ms mx).mp ((h.edge _ _ _).mp edge)
  have a₀ := hit _ _ _ _ _ _ mt ts c₀ su j b e (fun bad => neg ((h.edge _ _ _).mpr bad))
  have ev := map_at (h.map ((sp _).mp (sub _ mx))) ((h.edge _ _ _).mpr a₀)
  rw [← (agree.symm.trans ev)]
  exact (mw.2 _ ((h.mem _ _).mpr bit)).2

end
end IU11121.Spectra.FreshRows
