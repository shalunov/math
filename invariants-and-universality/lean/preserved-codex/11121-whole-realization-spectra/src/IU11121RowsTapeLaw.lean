import IU11121RowsTapeLower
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

def TapeLevel (V : ZFCModel.{0}) (κ : Measured.Kind) (N p T Z l S : V.obj) :=
  ∀ w, V.mem w S ↔ V.mem w Z ∧ TapeEnd V κ N p T l w

theorem tapeLevelD (std : StandardApp V) (κ : Measured.Kind) (N p T Z l S : Nat) :
    V.D (fun z => TapeLevel V κ (z N) (z p) (z T) (z Z) (z l) (z S)) := by
  unfold TapeLevel
  repeat' first | apply tapeEndD std | apply D.atom | apply D.every | apply D.both | apply D.iff

theorem TapeLevel.local (lev : TapeLevel V κ N p T Z l S)
    (sp : Space V J Z) (kj : V.sub K J) (cut : TapeCut V κ N K l) :
    Controls V Z S K := by
  have move (x y) (mx : V.mem x Z) (my : V.mem y Z)
      (eq : ∀ i t, V.mem i K → (V.atPair x i t ↔ V.atPair y i t)) (m : V.mem x S) : V.mem y S := by
    obtain ⟨_,s,ms,nd,hit⟩ := (lev _).mp m
    obtain ⟨u,mu,ux⟩ := restricted ((sp _).mp mx) kj
    have uy : V.sub u y := by
      intro z mz
      obtain ⟨i,mi,rfl⟩ := mu.1 _ mz
      exact (eq _ _ mi).mp (ux _ mz)
    exact (lev _).mpr ⟨my,s,ms,nd,(hit.restricted nd cut (fun _ m => m) mu
      ((sp _).mp mx) ux).larger uy⟩
  exact fun x y mx my eq => ⟨move x y mx my eq,move y x my mx (fun _ _ m => (eq _ _ m).symm)⟩

theorem tape_levels (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (sq : V.Product V.omega V.omega J) (law : Data V J Z b c g μ)
    (κ : Measured.Kind) (p T : V.obj) :
    ∃ f, V.Map f V.omega c ∧ ∀ l, V.mem l V.omega → TapeLevel V κ N p T Z l (V.app f l) := by
  obtain ⟨r,h⟩ := V.relate V.omega c (push N (push p (push T (V.env Z))))
    (fun z => TapeLevel V κ (z 2) (z 3) (z 4) (z 5) (z 0) (z 1)) (by apply tapeLevelD std)
  change V.Rel V.omega c r (TapeLevel V κ N p T Z) at h
  apply select h
  intro l ml
  obtain ⟨S,t⟩ := V.cut Z (push N (push p (push T (V.env l))))
    (fun z => TapeEnd V κ (z 1) (z 2) (z 3) (z 4) (z 0)) (by apply tapeEndD std)
  change TapeLevel V κ N p T Z l S at t
  obtain ⟨K,fk,_,cut⟩ := tape_cut sc sq κ ⟨l,ml⟩ (finite_zero V J)
  exact ⟨S,(law.led.1 _).mpr ⟨fun _ m => ((t _).mp m).1,K,fk,t.local law.alg.1 fk.1 cut⟩,t⟩

theorem TapeLevel.bound (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k l : Iℕ V} (nd : Node V.toSets κ N r k.val) (below : k ≤ l)
    (sq : V.Product V.omega V.omega J) (law : Data V J Z b c g μ)
    (lev : TapeLevel V κ N p T Z l.val S) (md : V.mem S c)
    (pb : 0 < β) (wt : Weight α β x) (att : Attains V κ N p T r α.val β.val l.val) :
    V.sub x (V.app μ S) := by
  obtain ⟨K,fk,_,cut⟩ := tape_cut sc sq κ l (finite_zero V J)
  obtain ⟨Y,sp⟩ := V.map_space K V.two
  obtain ⟨E,tab⟩ := tabulate V K S
  have read (w) : V.mem w E ↔ V.mem w Y ∧ TapeEnd V κ N p T l.val w := by
    constructor
    · intro m
      obtain ⟨mw,z,mz,wz⟩ := (tab _).mp m
      obtain ⟨m,s,t,ns,hit⟩ := (lev _).mp mz
      exact ⟨(sp _).mpr mw,s,t,ns,hit.restricted ns cut (fun _ h => h) mw ((law.alg.1 _).mp m) wz⟩
    rintro ⟨mw,s,t,ns,hit⟩
    have m := (sp _).mp mw
    obtain ⟨v,mv,e⟩ := pad fk.1 m
    have wv := (graph_sub m mv fk.1).mpr (fun _ h => (e _ (fk.1 _ h)).1 h)
    exact (tab _).mpr ⟨m,_,(lev _).mpr ⟨(law.alg.1 _).mpr mv,s,t,ns,hit.larger wv⟩,wv⟩
  have q := value law.alg.1 law.led (law.sub (law.field md)) fk
    (lev.local law.alg.1 fk.1 cut) tab sp
  rw [← law.same md] at q
  exact IU11122.weight_cross_bound pb (space_pos fk.2 sp) wt q
    (tape_lower std sc tree nd below sp fk.2 cut read att)

end
end IU11121.Spectra.FreshRows
