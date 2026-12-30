import B2LowerTransfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

theorem descentBook.upperRow
    (h : descentBook G a₀ X ξ τ W A j B K L Q)
    (tag : moveTag V m κ p n v N) (k : V.atPair K (V.ordered f m) α) :
    V.mem τ α ∧ rankFragment V V.omega V.empty δ a₀.H G.C (V.app W τ) A X f κ N α (V.succ α) := by
  obtain ⟨_,_,_,⟨y,_,_,_,_,_,_,_,e,z,t,rfl,r⟩,_⟩ := (h.upper _ _ _).mp k
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  obtain ⟨rfl,d⟩ := ordered_inj (tag.symm.trans z)
  obtain ⟨_,rfl⟩ := ordered_inj (d.trans t)
  exact ⟨y,r⟩


theorem rankFragment.pushed
    (s : levels V δ H)
    (r : rankFragment V V.omega V.empty δ H G.C (V.app W τ) A X f κ N α η)
    (y : V.atPair N c z) : V.mem (V.ordered X f) (V.app W τ) := by
  obtain ⟨k,_,_,v⟩ := r
  obtain ⟨_,_,_,_,_,_,_,m,_,_,e,_⟩ := (((widthFragment.read s k).mp v) _ _).mp y
  exact (pair_domain m e.1).2

theorem arenaRanks.relocate
    (p : arenaRanks G δ X γ H A j i τ W A₀ B₀ b) (o : V.Ordinal β) (q : V.mem τ β)
    (s : levels V δ L)
    (t : rankFragment V V.omega V.empty δ L G.C (V.app W τ) A₀ X f ν R β (plusThree V β)) :
    ∃ y, V.mem y γ ∧ V.mem τ y ∧
      rankFragment V V.omega V.empty δ L G.C (V.app W τ) A₀ X f ν R y (plusThree V y) := by
  obtain ⟨nd,T,tape,r⟩ := t
  obtain ⟨U,D,a⟩ := tape.frame (plusThree.ordinal o)
    (below_top (below_top (at_top _ _))) p.lower q
  obtain ⟨y,_,_,_,yb,_,ty,_,row,eq⟩ := p.bound.lower a (fun _ p => p) p.lower o q
  refine ⟨y,p.large.bound.1 _ p.cap _ yb,ty,row.fragment s nd ?_⟩
  intro c z
  rw [(widthFragment.read s nd).mp r]
  refine and_congr_right fun cc => and_congr_right fun _ => ?_
  unfold typeTrial
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun m =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact (eq _ _ cc ((p.inputs _).mpr m)).symm

theorem descentBook.noWordRival
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : arenaRanks G δ X γ H A j i τ W A₀ B₀ b)
    (l : Inaccessible V δ) (a : firstArenaRank V X δ τ)
    (tag : moveTag V m κ p n v N) (k : V.atPair K (V.ordered f m) j)
    (fresh : freshRecord G a₀ d c X τ W A₀ f n u v j κ N) :
    ¬rivalOccurrence V ξ j K L f m n κ β := by
  rintro ⟨ν,r,w,α,nk,_,rep,az,kw,_,bad,_⟩
  obtain ⟨_,_,_,_,_,_,_,_,z,_,_,law,_,_,_,_,hit,_⟩ := fresh
  obtain ⟨_,small,bz,q,_,_,_,_,_,_,_,z,y,rfl,rfl,rfl,t⟩ := (h.reply _ _ _).mp rep
  obtain ⟨rfl,rfl⟩ := ordered_inj z
  obtain ⟨rfl,rfl⟩ := ordered_inj y
  have u := h.upperRow tag k
  have u' := h.upperRow tag kw
  obtain ⟨oj,_,gj,_⟩ := p₀.large.matching
  have oa := ord_mem (ordinal_succ_native oj) az
  have v₀ := rowLimit.ofNotLast p₀.large.bound p₀.large.height
    (p₀.large.bound.1 _ p₀.large.large _ l.2.1) p₀.limit
  have base {F : V.obj} (m : V.mem (V.ordered X F) (V.app W τ)) :
      playBase G δ (V.ordered X F) τ W A₀ := ⟨p₀.rank,p₀.lower,p₀.woodin,m,p₀.inputs⟩
  obtain ⟨_,bg,tb,tr⟩ := p₀.relocate (ord_mem (ordinal_succ_native oj) bz) q a₀.levelsOk t
  obtain ⟨y,lo,hi,t'⟩ := rankFragment.lowerTransfer
    (base (u.2.pushed a₀.levelsOk hit)) (base (u'.2.pushed a₀.levelsOk hit))
    l a₀.levelsOk a v₀ bg tb law.2.2.1 law.2.1 nk gj oj u.1 oa u'.1 tr u.2 u'.2
  have yα := oa.1 _ hi _ (below_top (below_top (at_top V y)))
  exact bad y ((h.reply _ _ _).mpr ⟨((h.upper _ _ _).mp kw).1,small,(ordinal_succ_native oj).1 _ az _ yα,
    lo,_,_,ν,r,_,_,_,rfl,rfl,rfl,rfl,rfl,t'⟩) (oa.1 _ hi _ (at_top _ _))


end IU13B2.Dyadic.InternalTree.Loom
