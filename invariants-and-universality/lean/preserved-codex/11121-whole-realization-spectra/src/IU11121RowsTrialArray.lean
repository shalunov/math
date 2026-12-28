import IU11121RowsFreshTrials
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

def TrialArray (V : ZFCModel.{0}) (J S A f g : V.obj) :=
  ∀ n, V.mem n V.omega → ∀ w, V.mem w (V.app g n) ↔
    V.mem w S ∧ ∃ x, V.mem x A ∧ RowView V J (V.app f n) w x

theorem trial_array (std : StandardApp V)
    (P : Data V L Z b c d μ) (Q : Data V J X b' c' g' ν)
    (ms : V.mem S b) (ma : V.mem A b') (tr : FreshTrials V J L f) :
    ∃ g, V.Map g V.omega b ∧ TrialArray V J S A f g := by
  obtain ⟨R,rr⟩ := V.relate V.omega b (push J (push S (push A (V.env f))))
    (fun z => ∀ w, V.mem w (z 1) ↔ V.mem w (z 3) ∧
      ∃ x, V.mem x (z 4) ∧ RowView V (z 2) (V.app (z 5) (z 0)) w x)
    (by unfold RowView;solveTree11121 std)
  change V.Rel V.omega b R (fun n U => ∀ w, V.mem w U ↔ V.mem w S ∧
    ∃ x, V.mem x A ∧ RowView V J (V.app f n) w x) at rr
  apply select rr
  intro n mn
  obtain ⟨p,ln⟩ := lens_of Q.alg.1 P.alg.1 (tr.1 _ mn).1 (tr.1 _ mn).2
  obtain ⟨U,mu,pre,_⟩ := ln.law_readout P Q ma
  obtain ⟨B,cap⟩ := intersection V.laws S U
  refine ⟨B,P.cap ms mu cap,?_⟩
  intro w
  rw [cap,pre]
  apply and_congr_right
  intro mw
  have m := P.sub ms _ mw
  exact ⟨fun h => ⟨_,h.2,fun i mi => (ln.view w m i mi).symm⟩,fun ⟨x,mx,view⟩ =>
    ⟨m,(show V.app p w = x from V.map_ext ((Q.alg.1 _).mp (ln.mp.2 _ m).1)
      ((Q.alg.1 _).mp (Q.sub ma _ mx)) fun i mi => (ln.view w m i mi).trans (view _ mi)).symm ▸ mx⟩⟩

theorem TrialArray.hit (arr : TrialArray V J S A f g)
    (P : Data V L Z b c d μ) (Q : Data V J X b' c' g' ν)
    (pos : IU11121.Positive V.toSets b μ S) (pa : IU11121.Positive V.toSets b' ν A)
    (tr : FreshTrials V J L f) (mg : V.Map g V.omega b) :
    ∃ n, V.mem n V.omega ∧ V.app μ (V.app g n) ≠ V.empty := by
  obtain ⟨a,e,ap,lt,no⟩ := omitted_fraction Q pa
  obtain ⟨B,K,mb,fin,ctl,rate⟩ := positive_local P pos ap lt
  obtain ⟨n,mn,away⟩ := tr.2 _ fin
  obtain ⟨p,ln⟩ := lens_of Q.alg.1 P.alg.1 (tr.1 _ mn).1 (tr.1 _ mn).2
  obtain ⟨D,md,pre,eq,_⟩ := ln.law_readout P Q
    (inO (sigma_field Q.probability.1) Q.alg.2.1.2.1 pa.1)
  obtain ⟨H,sub,sep,cd⟩ := fresh_controls P.alg.1 Q.alg.1 ln pre away
  obtain ⟨U,cu⟩ := intersection V.laws B D
  obtain ⟨T,ct⟩ := intersection V.laws B S
  obtain ⟨mu,mul⟩ := support_law P mb md fin.1 sub sep ctl cd cu
  obtain ⟨E,ph,df⟩ := positive_excess P (P.cap mb pos.1 ct) mu
    (rate _ _ (by rw [eq];exact no) mul T ct)
  refine ⟨n,mn,fun z => ph.2 (empty_bound (V:=V) ?_)⟩
  rw [← z]
  apply P.mono ph.1 (mg.2 _ mn).1
  intro w m
  obtain ⟨u,abs⟩ := (df _).mp m
  obtain ⟨bw,sw⟩ := (ct _).mp u
  have wz := P.sub mb _ bw
  refine (arr n mn w).mpr ⟨sw,V.app p w,?_,fun _ mi => (ln.view _ wz _ mi).symm⟩
  by_contra miss
  exact abs ((cu _).mpr ⟨bw,(pre _).mpr ⟨wz,(onO _ _ _ _).mpr ⟨(ln.mp.2 _ wz).1,miss⟩⟩⟩)

end
end IU11121.Spectra.FreshRows
