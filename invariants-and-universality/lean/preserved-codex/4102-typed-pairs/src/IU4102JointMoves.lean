import IU4102TypedWitness
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}

structure DiagramMove (w a L W U D T : V) : Prop where
  per : TreeAction w a L W U
  source : RawAddressData w a D
  target : RawAddressData w a T
  acts : MovedDiagram w a L W U D T

def BankBelow (U U' k : V) : Prop := ∀ i, i ∈ k → ∀ m n, rel U i m n ↔ rel U' i m n

theorem DiagramMove.cell (move : DiagramMove w a L W U D T) (mn : rel U k m n)
    (mx : rel D k m x) (ny : rel T k n y) : MovedCell w L W U k x y := by
  obtain ⟨f,df,mx⟩ := mx
  obtain ⟨g,tg,ny⟩ := ny
  exact (move.acts.rank move.source df tg).entry move.per.toSlotBank (move.source.roster df) mn mx ny

theorem DiagramMove.link (H : ZF V) (move : DiagramMove w a L W U D T)
    (ki : succ k i) (mn : rel U i m n) (rb : rel U k r b) :
    LinkBit D i m r ↔ LinkBit T i n b := by
  obtain ⟨ia,mw,nw⟩ := move.per.types mn
  obtain ⟨x,mx⟩ := move.source.cellAt ia mw
  obtain ⟨y,ny⟩ := move.target.cellAt ia nw
  have mask : MovedMask U k x y := by
    rcases move.cell mn mx ny with ⟨zi,_⟩|⟨j,ji,mask⟩|⟨li,_⟩
    · exact (zi k (succMem ki)).elim
    · exact (predEq H ji ki) ▸ mask
    · exact (li.2 ⟨k,ki⟩).elim
  have read := move.per.maskRead mask rb
  exact ⟨fun ⟨t,mt,rt⟩ => ⟨y,ny,read.mp ((move.source.cellUnique mt mx) ▸ rt)⟩,
    fun ⟨t,nt,bt⟩ => ⟨x,mx,read.mpr ((move.target.cellUnique nt ny) ▸ bt)⟩⟩

theorem DiagramMove.coincide (H : ZF V) (trees : AddressTrees w a L W)
    (u : DiagramMove w a L W U D T) (v : DiagramMove w a L W U' D' T₁)
    (before : BankBelow U U' k) (mn : rel U k m n) (rb : rel U' k r b)
    (mx : rel D k m x) (rx : rel D' k r x) (ny : rel T k n y) (bz : rel T₁ k b z) : y = z := by
  have ka := (u.per.types mn).1
  have gx : CellShape w k x := by
    obtain ⟨f,df,fx⟩ := mx
    exact (typed (u.source.roster df) fx).2
  have gz : CellShape w k z := by
    obtain ⟨g,tg,gz⟩ := bz
    exact (typed (v.target.roster tg) gz).2
  obtain ⟨c,_,eq⟩ := u.per.cell H trees ka gx
  refine ((eq y).mp (u.cell mn mx ny)).trans (Eq.symm ((eq z).mp ?_))
  rcases v.cell rb rx bz with ⟨zk,e⟩|⟨j,jk,mask⟩|⟨lk,path⟩
  · exact .inl ⟨zk,e⟩
  · refine .inr (.inl ⟨j,jk,fun l => (mask l).trans ?_⟩)
    exact exists_congr fun p => and_congr_right fun _ => (before j (succMem jk) p l).symm
  · have carry := (v.per.pathExact H trees ka lk (gx.2.2 lk) (gz.2.2 lk)).mp path
    refine .inr (.inr ⟨lk,(u.per.pathExact H trees ka lk (gx.2.2 lk) (gz.2.2 lk)).mpr ?_⟩)
    intro t h p q xp zq
    have pq := carry t h p q xp zq
    obtain ⟨_,_,th,_⟩ := xp
    exact (before h (ladderRankBelow trees.ladders th) p q).mpr pq

theorem DiagramMove.below (H : ZF V) (trees : AddressTrees w a L W)
    (u : DiagramMove w a L W U D T) (v : DiagramMove w a L W U' D' T₁)
    (ka : k ∈ a) (before : BankBelow U U' k) (r : RawBelow D D' k) : RawBelow T T₁ k := by
  intro i ik f
  have ia := trees.height.1 k ka i ik
  obtain ⟨g,tg⟩ := total u.target.family ia
  obtain ⟨h,th⟩ := total v.target.family ia
  have eq : g = h := by
    apply sameGraph H (u.target.roster tg) (v.target.roster th)
    intro n y z ny nz
    obtain ⟨m,mn⟩ := u.per.ontoAt ia (typed (u.target.roster tg) ny).1
    obtain ⟨x,df,kf,mx⟩ := u.source.cellAt ia (u.per.types mn).2.1
    exact u.coincide H trees v (fun j ji => before j ((ordMember trees.height ka).1 i ik j ji))
      mn ((before i ik m n).mp mn) ⟨df,kf,mx⟩ ⟨df,(r i ik df).mp kf,mx⟩
      ⟨g,tg,ny⟩ ⟨h,th,nz⟩
  subst h
  exact ⟨fun tf => (unique u.target.family tg tf) ▸ th,
    fun tf => (unique v.target.family th tf) ▸ tg⟩


end IU4102.Native
