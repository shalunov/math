import IU11121RowsLabelCluster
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

def ApproxTree (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N r q : V.obj) :=
  ShapedGraph V κ Φ N q ∧ ∀ L : Iℕ V,
    ∃ p T, InternalTree.Tree V.toSets κ Φ N p T r ∧ MatchBelow V κ N p q L.val

def upto (V : ZFCModel.{0}) (k : V.obj) := number V k + 1

theorem upto_mem (mk : V.mem k V.omega) : V.mem k (upto V k).val := by
  rw [upto,next_val,num_recover mk]
  exact (V.mem_succ _ _).mpr (.inr rfl)

theorem approximate_map (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (approx : ApproxTree V κ Φ N r q) :
    ∃ U, V.Map q U (tower V V.omega 10) ∧
      ∀ s, V.mem s U → ∃ k, Node V.toSets κ N s k := by
  obtain ⟨T,all⟩ := all_nodes std κ sc
  obtain ⟨U,rd⟩ := V.cut T (V.env q) (fun z => ∃ y, V.atPair (z 1) (z 0) y) (by sets16410)
  have dom (s) : V.mem s U ↔ ∃ y, V.atPair q s y := by
    refine ⟨fun m => ((rd _).mp m).2,?_⟩
    rintro ⟨y,e⟩
    obtain ⟨k,sh⟩ := shaped_pair approx.1 e
    exact (rd _).mpr ⟨(all _).mpr ⟨k,sh.1⟩,y,e⟩
  have app (s y) (e : V.atPair q s y) : V.app q s = y := by
    obtain ⟨k,sh⟩ := shaped_pair approx.1 e
    obtain ⟨p,A,tr,match'⟩ := approx.2 (upto V k)
    obtain ⟨_,mp⟩ := tr.1
    have read := match' _ _ sh.1 (upto_mem sh.1.1)
    exact V.laws.application q s y e
      (fun z ez => (map_at mp ((read z).mpr ez)).symm.trans (map_at mp ((read y).mpr e)))
  refine ⟨U,⟨?_,?_⟩,fun _ h => (all _).mp ((rd _).mp h).1⟩
  · intro t mt
    obtain ⟨s,k,z,_,rfl⟩ := approx.1 _ mt
    exact ⟨s,(dom _).mpr ⟨z,mt⟩,by rw [app s z mt]⟩
  intro s ms
  obtain ⟨y,ey⟩ := (dom _).mp ms
  obtain ⟨_,sh⟩ := shaped_pair approx.1 ey
  rw [app s y ey]
  exact ⟨label_global sc sh,ey⟩

theorem match_domain (mp : V.Map p T A) (mq : V.Map q U B) (h : MatchBelow V κ N p q l)
    (nd : Node V.toSets κ N s k) (mk : V.mem k l) : V.mem s T ↔ V.mem s U :=
  ⟨fun m => (pair_domain mq ((h _ _ nd mk _).mp (mp.2 _ m).2)).1,
    fun m => (pair_domain mp ((h _ _ nd mk _).mpr (mq.2 _ m).2)).1⟩

theorem match_value (mp : V.Map p T A) (mq : V.Map q U B) (h : MatchBelow V κ N p q l)
    (nd : Node V.toSets κ N s k) (mk : V.mem k l) (ms : V.mem s U) :
    V.app p s = V.app q s := map_at mp ((h _ _ nd mk _).mpr (mq.2 _ ms).2)

theorem match_child (mp : V.Map p T A) (mq : V.Map q U B) (h : MatchBelow V κ N p q l)
    (mk : V.mem (V.succ k) l) :
    Child V.toSets κ N T s k v ↔ Child V.toSets κ N U s k v :=
  ⟨fun x => ⟨(match_domain mp mq h x.2.1 mk).mp x.1,x.2⟩,
    fun x => ⟨(match_domain mp mq h x.2.1 mk).mpr x.1,x.2⟩⟩

end
end IU11121.Spectra.FreshRows
