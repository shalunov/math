import IU11121RowsBoundFailures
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
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

variable {d₀ d₁ w₀ w₁ U₀ U₁ : V.obj}

variable {b' c' g' : V.obj}

open IU16410.CohenRealization
variable {ι : V.obj → W.obj} {G₀ : Set V.obj}
variable {F₁ Z₁ w₁' J₁ : W.obj}

def RunsForever (V : ZFCModel.{0}) (p T w : V.obj) :=
  ∀ i, V.mem i V.omega → ∃ s y, V.mem s T ∧ V.atPair s i y ∧ MatchesTape V p T s w

theorem Matched.run (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (gen : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (bc : BaseChange V W ι) (mat : GenericMatrix V G₀ W ι F₁)
    (mp : p ∈ G₀) (hit : MatchesTape W (ι p) (ι T) F₁ w₁') :
    RunsForever W (ι p) (ι T) w₁' := by
  intro a ma
  obtain ⟨i,mi,rfl⟩ := bc.naturals ma
  obtain ⟨s,ms,sf,y,sy⟩ := matrix_branch sc gen bc mat mp tr i mi
  exact ⟨_,_,(bc.mem _ _).mpr ms,(bc.edge _ _ _).mpr sy,hit.initial sf⟩

theorem Adherent.runs_back (std : StandardApp V) (bc : BaseChange V W ι)
    (sc : Scale V.toSets Φ N) (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (sq : V.Product V.omega V.omega J) (law : Data V J Z b c g μ)
    (cl : ProductClosed V Z c S)
    (near : Adherent W (ι J) (ι S) w₁') (mw : W.Map w₁' (ι J) W.two)
    (hit : RunsForever W (ι p) (ι T) w₁') :
    ∃ w, V.mem w S ∧ LiveTape V κ N p T w := by
  apply long_matches std sc tr sq law cl
  intro i mi
  obtain ⟨a,v,ma,av,m⟩ := hit _ ((bc.nat _).mpr mi)
  obtain ⟨s,ms,rfl⟩ := (bc.members _ _).mp ma
  obtain ⟨k,nd⟩ := labelled tr ms
  obtain ⟨_,mf⟩ := nd.2.1
  have ik := (bc.mem _ _).mp (pair_domain (bc.map mf) av).1
  obtain ⟨K,fk,_,cut⟩ := tape_cut sc sq κ ⟨_,nd.1⟩ (finite_zero V J)
  obtain ⟨x,mx,eq⟩ := near (ι K) ⟨(bc.sub _ _).mpr fk.1,bc.finite fk.2⟩
  obtain ⟨w,mw',rfl⟩ := (bc.members _ _).mp mx
  have wm := (law.alg.1 _).mp (((cl.adhesion law _).mp mw').1)
  refine ⟨w,mw',k,nd.1,(ord_mem V.omega_ord nd.1).1 _ ik,s,ms,nd,?_⟩
  intro t l n g P y mt ts ct sy j a ya neg
  have ml := (pair_domain mf sy).1
  have my := nd.2.2 _ ml
  rw [map_at mf sy] at my
  have mk := cut _ _ ml (pair_domain my ya).1
  have q := m _ _ _ _ _ _ ((bc.mem _ _).mpr mt) ((bc.sub _ _).mpr ts)
    (bc.cell_up tr mt ct) ((bc.edge _ _ _).mpr sy) _ _ ((bc.edge _ _ _).mpr ya)
    (fun e => neg ((bc.edge _ _ _).mp e))
  have e := eq _ ((bc.mem _ _).mpr mk)
  rw [bc.app wm (fk.1 _ mk),bc.ordered,map_at mw q] at e
  exact bc.inject e ▸ (wm.2 _ (fk.1 _ mk)).2

end
end IU11121.Spectra.FreshRows
