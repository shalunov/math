import IU13BMountNearDuoSheetReaderWindowGrades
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

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
theorem term_rank (c : RegularCut M Y δ H K) (y : Local M Y) (b : Bounds M Y)
    (wd : M.mem M.omega δ) (tk : M.mem τ K) (lk : M.mem L K) (rk : M.mem ρ K)
    (tl : M.sub τ L) (ey : M.mem E Y) (w : LowTerms M Y τ L ρ E V) :
    M.mem V K := by
  have sub := y.trans _ c.inner
  obtain ⟨V',vy,w'⟩ := y.bounded_chart b (sub _ tk) (sub _ lk) (sub _ rk) ey tl
  have eq := M.laws.ext V V' fun x => (w x).trans (w' x).symm
  rw [←eq] at vy
  have h := c.relative_local y wd
  obtain ⟨I,ik,i⟩ := h.square lk
  obtain ⟨U,uk,u⟩ := h.toStocks.internal_power ik
  obtain ⟨B,bk,p,t⟩ := c.hist.bounds c.top c.lim _ (h.pair uk rk)
  have ub := t _ p U ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have rb := t _ p ρ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨W,wk,r⟩ := h.square bk
  apply c.downward vy wk
  intro z zv
  obtain ⟨f,a,D,C,fy,ar,d,_,_,rfl⟩ := (w z).mp zv
  have fi : M.sub f I := by
    intro x xf
    obtain ⟨j,dj,rfl⟩ := d.2.map.1 _ xf
    exact (i _).mpr ⟨_,_,tl _ (d.1 _ dj),(d.2.map.2 _ dj).1,rfl⟩
  have fu := (u f).mpr ⟨c.downward fy ik fi,fi⟩
  exact (r _).mpr ⟨_,_,t _ ub _ fu,t _ rb _ ar,rfl⟩

theorem grade_bound (h : Grade M X V M.omega δ) (s : M.sub Y X) : NoCofinalMap M Y V δ := by
  intro f fy m cf
  obtain ⟨x,xd,b⟩ := h.2.2.2 _ (s _ fy) m
  obtain ⟨i,iv,p⟩ := cf _ xd
  have y := b _ iv _ (m.2 _ iv).1 (m.2 _ iv).2
  rcases p with eq|lt
  · exact not_self M _ (eq.symm ▸ y)
  exact not_self M _ ((ord_mem h.1 xd).1 _ y _ lt)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


