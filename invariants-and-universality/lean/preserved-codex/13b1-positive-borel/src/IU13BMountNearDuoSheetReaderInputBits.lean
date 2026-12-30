import IU13BMountNearDuoSheetReaderRunDates
import IU13BMountNearDuoSheetReaderBits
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)

include sys in
theorem RunSystem.input (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)
    (bits : Bits M U p) (iw : M.mem i M.omega) :
    M.app p (M.app Clock i) = M.one ↔ M.mem i z := by
  have cw := (sys.clk.1.2 _ iw).1
  have valid := sys.valid ok run
  obtain ⟨_,init,log⟩ := run
  rcases index_split ok cw with eq|⟨n,nw,eq⟩
  · obtain ⟨_,_,b,q,r,h⟩ := sys.initial init
    have ie := clock_at sys.clk (i := M.empty) M.laws.infinity.1.1 iw
      (eq.trans sys.clk.2.1.symm)
    rw [bits.entry cw (by rw [eq,log.2.1]; exact r : M.app U (M.app Clock i) = M.ordered b q),ie]
    exact h
  obtain ⟨a,X,f,h,j,ms,ls,cs,r,now,_,date,_,chart⟩ := valid n nw
  have qd := (log.1.2 _ nw).1
  have draw := log.2.2 _ nw
  rw [now] at qd draw
  obtain ⟨b,inp⟩ := feed M Clock z r.n
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,out,⟨k,kw,sel⟩,pick,turn,_⟩,d₁⟩ :=
    sys.book.read chart qd inp
  have et := date.trans eq.symm
  rcases sel with ⟨_,zero,_⟩|⟨odd,_⟩
  · rw [eq,bits.entry (M.laws.infinity.1.2 _ nw) ((draw.unique d₁).trans out),
      turn.external zero,pick zero,inp.2]
    constructor
    · rintro ⟨j,jw,e,hz⟩
      exact clock_at sys.clk iw jw (e.symm.trans et) ▸ hz
    exact fun hi => ⟨i,iw,et,hi⟩
  exact (clock_separate sys.clk kw iw (et.symm.trans odd)).elim
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

