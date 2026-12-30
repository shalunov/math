import IU13BMountNearScreen
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

theorem screen_iff {φ : Formula} (sc : Scans a₀ φ) :
    Screen M φ (M.succ θ) δ Tower a₀.sats e.atoms.domain e.atoms.arity e.payload e.lang M.omega M.empty M.one Par a₀.var (M.app W M.omega) (M.power a₀.PP) (Frame.child M) (Frame.masks M) a₀.enc a₀.main u ↔ Everywhere e u := by
  obtain ⟨_,lev⟩ := a₀.lev.1
  constructor
  · intro h β bt db d q g ud qw ar gm truth
    obtain ⟨ut,dd⟩ := pair_domain e.dm ud
    exact (sc _ bt db _ _ _ dd qw gm).mp
      (h β _ _ _ d q _ g _ _ ⟨rfl,bt,db,(lev.2 _ bt).2,(a₀.satMap.2 _ bt).2,ud,qw,rfl,ar,
        gm,(e.pm.2 _ ut).2,(e.lm.2 _ ut).2,truth⟩)
  intro h β η U S d q n g B C data
  obtain ⟨rfl,bt,db,rank,sat,ud,qw,rfl,ar,gm,pay,lang,truth⟩ := data
  rw [←map_at lev rank] at gm ⊢
  rw [←map_at e.pm pay,←map_at e.lm lang,←map_at a₀.satMap sat] at truth
  exact (sc _ bt db _ _ _ (pair_domain e.dm ud).2 qw gm).mpr
    (h β bt db d q g ud qw ar gm truth)

theorem screened (e : Equipped a₀ Tree Subtype High Cap) (E : M.obj) :
    ∃ L, ∀ u, M.mem u L ↔ M.mem u E ∧ Everywhere e u := by
  obtain ⟨φ,sc⟩ := scans a₀
  obtain ⟨L,row⟩ := M.cut E (push (M.succ θ) (push δ (push Tower (push a₀.sats (push e.atoms.domain (push e.atoms.arity (push e.payload (push e.lang (push M.omega (push M.empty (push M.one (push Par (push a₀.var (push (M.app W M.omega) (push (M.power a₀.PP) (push (Frame.child M) (push (Frame.masks M) (push a₀.enc ((M.env a₀.main))))))))))))))))))))
    (fun s => Screen M φ (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 16) (s 17) (s 18) (s 19) (s 0))
    (screen_D M φ 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 0)
  exact ⟨L,fun _ => (row _).trans (and_congr Iff.rfl (screen_iff (e := e) sc))⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
