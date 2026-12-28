import IU11121RowsDigitCount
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

def CarriesFull (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (J : V.obj) :=
  ∀ X b c g μ, Data V J X b c g μ → ∀ H, MeetsPositive V b μ H →
    ∀ X' b' c' g' μ', Data W (ι J) X' b' c' g' μ' →
      ∀ A, IU11121.Positive W.toSets b' μ' A →
        ∃ u, V.mem u X ∧ V.mem u H ∧ W.mem (ι u) A

theorem lens_of (sp : Space V J X) (sz : Space V L Z) (mh : V.Map h J L)
    (inj : V.InjOn h J) : ∃ p, Lens V L Z J X h p := by
  obtain ⟨p,mp,view⟩ := project_map sz sp mh
  exact ⟨p,mh,inj,mp,view⟩

theorem lens_pos {b' c' g' : V.obj} (law : Data V L Z b c g μ)
    (cut : Data V J X b' c' g' ν) (ln : Lens V L Z J X h p)
    (pos : IU11121.Positive V.toSets b' ν A) :
    ∃ B, IU11121.Positive V.toSets b μ B ∧ Pre V.toSets Z p A B := by
  obtain ⟨B,mb,pre,e,_⟩ := ln.law_readout law cut pos.1
  exact ⟨B,⟨mb,fun eq => pos.2 (e.symm.trans eq)⟩,pre⟩

theorem full_reindex {b' c' g' : V.obj} (law : Data V L Z b c g μ)
    (cut : Data V J X b' c' g' ν) (ln : Lens V L Z J X h p)
    (onto : V.Onto h J L) (full : MeetsPositive V b' ν H) :
    ∃ K, MeetsPositive V b μ K ∧ ∀ w, V.mem w K → V.mem (V.app p w) H := by
  obtain ⟨f,mf,inj,_,inv⟩ := inverse ln.mh ln.ih onto
  obtain ⟨q,rev⟩ := lens_of law.alg.1 cut.alg.1 mf inj
  obtain ⟨K,pre⟩ := project_event ln.mp H
  refine ⟨K,?_,fun _ m => ((pre _).mp m).2⟩
  intro B pos
  obtain ⟨A,pa,qa⟩ := lens_pos cut law rev pos
  obtain ⟨x,mx,xh⟩ := full _ pa
  obtain ⟨m,xq⟩ := (qa _).mp mx
  have z := (rev.mp.2 _ m).1
  have eq : V.app p (V.app q x) = x := by
    apply V.map_ext ((cut.alg.1 _).mp (ln.mp.2 _ z).1) ((cut.alg.1 _).mp m)
    intro i mi
    rw [ln.view _ z i mi,rev.view _ m _ (ln.mh.2 _ mi).1,inv _ mi]
  exact ⟨_,xq,(pre _).mpr ⟨z,eq.symm ▸ xh⟩⟩

theorem CarriesFull.reindex (carry : CarriesFull V W ι L)
    (bc : BaseChange V W ι) (eq : V.Equinum J L) : CarriesFull V W ι J := by
  intro X b c g μ cut H full X' b' c' g' μ' out A pos
  obtain ⟨h,mh,ih,oh⟩ := eq
  obtain ⟨Z,B,C,G,ν,law⟩ := Data.for_bits V L
  obtain ⟨p,ln⟩ := lens_of cut.alg.1 law.alg.1 mh ih
  obtain ⟨K,pk,rd⟩ := full_reindex law cut ln oh full
  obtain ⟨Z',B',C',G',ν',law'⟩ := Data.for_bits W (ι L)
  obtain ⟨p',ln'⟩ := lens_of out.alg.1 law'.alg.1 (bc.map mh) (bc.injOn mh ih)
  obtain ⟨S,ps,pre⟩ := lens_pos law' out ln' pos
  obtain ⟨w,mw,wk,hit⟩ := carry _ _ _ _ _ law K pk _ _ _ _ _ law' _ ps
  have m := ((pre _).mp hit).2
  rw [bc.view cut.alg.1 law.alg.1 ln out.alg.1 law'.alg.1 ln' mw] at m
  exact ⟨_,(ln.mp.2 _ mw).1,rd _ wk,m⟩

theorem preserves_cantor [Countable V.obj] (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (P : Presentation (InternalTree.order V.toSets κ Φ N))
    (g₀ : Generic (InternalTree.order V.toSets κ Φ N) G₀) :
    CarriesFull V (extension P g₀) (check P g₀) V.omega := by
  obtain ⟨d,C,bk⟩ := digit_book std sc
  obtain ⟨J,db⟩ := bit_domain std bk.1 (fun _ m => m)
  apply CarriesFull.reindex _ (ground_change P g₀) (digit_count sc bk db)
  intro X b c g μ cut H full X' b' c' g' μ' out A pos
  exact digit_preservation std sc P g₀ bk db cut full out pos

end
end IU11121.Spectra.FreshRows
