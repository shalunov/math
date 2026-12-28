import IU11121RowsClosedProjection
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

variable {b' c' g' : V.obj}

theorem projected_full (std : StandardApp V) (law : Data V L Z b c g μ)
    (cut : Data V J X b' c' g' ν) (sub : V.sub J L)
    (full : MeetsPositive V b' ν H) :
    ∃ K, V.sub K Z ∧ MeetsPositive V b μ K ∧
      ∀ w, V.mem w K → ∃ u, V.mem u X ∧ V.mem u H ∧ V.sub u w := by
  obtain ⟨K,rd⟩ := V.cut Z (push X (V.env H))
    (fun z => ∃ u, V.mem u (z 1) ∧ V.mem u (z 2) ∧ V.sub u (z 0)) (by sets16410)
  refine ⟨K,fun _ m => ((rd _).mp m).1,?_,fun _ m => ((rd _).mp m).2⟩
  intro A pos
  obtain ⟨S,cl,sa,ps⟩ := compact_part law pos
  obtain ⟨B,⟨U,op,df⟩,pr⟩ :=
    closed_projection std law.alg.1 cut.alg.1 sub law.led.1 cut.led.1 cl
  have mb := cut.diff cut.alg.2.1.2.1 (cut.open_event op) df
  obtain ⟨h,p,ln,rs⟩ := row_lens law.alg cut.alg sub
  obtain ⟨T,mt,pre,eq,_⟩ := ln.law_readout law cut mb
  have st : V.sub S T := by
    intro w mw
    have wz := law.sub ps.1 _ mw
    have x := (ln.mp.2 _ wz).1
    exact (pre _).mpr ⟨wz,(pr _).mpr ⟨x,w,mw,(graph_sub ((cut.alg.1 _).mp x)
      ((law.alg.1 _).mp wz) sub).mpr fun _ mi => (rs _ wz _ mi).symm⟩⟩
  have pb : IU11121.Positive V.toSets b' ν B := by
    refine ⟨mb,?_⟩
    intro e
    obtain ⟨a,ma⟩ := inhabited_of_ne (V:=V) ps.2
    have m := law.mono ps.1 mt st _ ma
    rw [eq,e] at m
    exact V.laws.empty_spec _ m
  obtain ⟨u,mu,uh⟩ := full _ pb
  obtain ⟨xu,w,mw,uw⟩ := (pr _).mp mu
  exact ⟨w,sa _ mw,(rd _).mpr ⟨law.sub ps.1 _ mw,u,xu,uh,uw⟩⟩

theorem digit_preservation [Countable V.obj] (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (P : Presentation (InternalTree.order V.toSets κ Φ N))
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (cut : Data V J X b c g μ) (full : MeetsPositive V b μ H)
    {Z₁ b₁ c₁ g₁ μ₁ A : (extension P g₀).obj}
    (out : Data (extension P g₀) (check P g₀ J) Z₁ b₁ c₁ g₁ μ₁)
    (pos : IU11121.Positive (extension P g₀).toSets b₁ μ₁ A) :
    ∃ u, V.mem u X ∧ V.mem u H ∧ (extension P g₀).mem (check P g₀ u) A := by
  obtain ⟨L,jb⟩ := joint_bits std bk.1 (fun _ m => m)
  obtain ⟨Z,b',c',g',ν,law⟩ := Data.for_bits V L
  obtain ⟨K,kz,pk,rd⟩ := projected_full std law cut (joint_in db jb fun _ m => m) full
  obtain ⟨w,u,_,_,mw,wz,mu,uw,hit,_⟩ :=
    borel_hit std sc P g₀ (side:=false) (by simp) bk db jb law kz pk out pos
  obtain ⟨v,xv,vh,vw⟩ := rd _ mw
  have e := sub_unique mu ((cut.alg.1 _).mp xv) ((law.alg.1 _).mp wz) uw vw
  exact ⟨v,xv,vh,e ▸ hit⟩

end
end IU11121.Spectra.FreshRows
