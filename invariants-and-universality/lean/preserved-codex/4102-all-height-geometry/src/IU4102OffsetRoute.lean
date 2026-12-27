import IU4102OffsetLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def OffsetRoute (w L u i d z F₀ : V) : Prop :=
  ∃ N, maps N w d ∧ (∀ n b, val N n b → ∃ r, rel L i n r ∧ tail u r b) ∧
    CanonicalRungRoute w L d N w z F₀

def offsetRouteF (w L u i d z F₀ : Nat) : F :=
  ex <| both (mapsF 0 (w+1) (d+1)) <|
    both (.all (.all (.imp (valF 2 1 0) (ex (both (relF (L+4) (i+4) 2 0) (tailF (u+4) 0 1))))))
      (canonicalRungRouteF (w+1) (L+1) (d+1) 0 (w+1) (z+1) (F₀+1))

theorem offsetRouteS (s : Nat → V) (w L u i d z F₀ : Nat) :
    sat (offsetRouteF w L u i d z F₀) s ↔
      OffsetRoute (s w) (s L) (s u) (s i) (s d) (s z) (s F₀) := by
  simp only [offsetRouteF,OffsetRoute,exS,andS,mapsS,sat,valS,relS,tailS,canonicalRungRouteS,push]

theorem OffsetRoute.uniqueRoute (H : ZF V) {w a L u i d z F₀ F₁ : V}
    (hw : omega w) (lad : ladder w a L) (left : OffsetRoute w L u i d z F₀)
    (right : OffsetRoute w L u i d z F₁) : F₀ = F₁ := by
  obtain ⟨N,gn,en,p⟩ := left
  obtain ⟨M,gm,em,q⟩ := right
  have eq : N = M := by
    apply sameGraph H gn gm
    intro k x y kx ky
    obtain ⟨r,kr,tx⟩ := en k x kx
    obtain ⟨s,ks,ty⟩ := em k y ky
    exact tailUnique H tx ((ladderRankUnique lad ks kr) ▸ ty)
  subst M
  exact canonicalRungRouteUnique H hw (omegaOrd H hw) p q

structure HighOffset (w L u i d F₀ : V) : Prop where
  slots : maps F₀ w w
  injective : inj F₀
  high : ∀ n l r b, val F₀ n l → rel L i n r → rel L d l b → ∃ c, tail u r c ∧ le c b

theorem actualOffsetRoute (H : ZF V) {w a L C E Q u i d z : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (ui : u ∈ i) (td : tail u i d) (ld : lim d)
    (src : ∀ n, LadderDomain L i n ↔ n ∈ w) (tgt : ∀ n, LadderDomain L d n ↔ n ∈ w)
    (zw : z ∈ w) :
    ∃ F₀, OffsetRoute w L u i d z F₀ ∧ HighOffset w L u i d F₀ := by
  have oi := ordMember ha ia
  have da := leTrans ha (lengthLe H oi td) (.inl ia)
  let req := fun n b => ∃ r, rel L i n r ∧ tail u r b
  obtain ⟨N,gn,en⟩ := codedGraph (A := el w) (T := el d) H ⟨w,fun _ => Iff.rfl⟩ req
    (ex (both (relF 3 4 2 0) (tailF 5 0 1))) (push L (push i fun _ => u))
    (by intros; simp only [req,exS,andS,relS,tailS,push]) (by
      intro n nw
      obtain ⟨r,nr⟩ := (src n).mpr nw
      have ri := ladderRankBelow lad nr
      obtain ⟨b,tb⟩ := tailExists H u (ordMember oi ri)
      refine ⟨b,offsetBelow H (ordMember oi ui) oi ui td ri tb,
        fun c => ⟨?_,fun e => ⟨r,nr,e.symm ▸ tb⟩⟩⟩
      rintro ⟨s,ns,tc⟩
      exact tailUnique H ((ladderRankUnique lad ns nr) ▸ tc) tb)
  have ow := omegaOrd H hw
  obtain ⟨F₀,route⟩ := actualCanonicalRungRoute H hw ha da ld lad tw ow
    (fun n => (tgt n).symm) (fun k kw => by
      obtain ⟨l,lw,s⟩ := hw.1.2 k kw
      exact ⟨l,lw,succMem s⟩) gn zw
  refine ⟨F₀,⟨N,gn,fun n b nb => ((en n b).mp nb).2,route⟩,route.1,
    canonicalRungRouteInj H hw route,?_⟩
  intro n l r b nl nr lb
  obtain ⟨c,nc⟩ := total gn (typed route.1 nl).1
  obtain ⟨_,s,ns,tc⟩ := (en n c).mp nc
  obtain ⟨_,ls,le'⟩ := canonicalRungRouteHigh route nl nc
  exact ⟨c,(ladderRankUnique lad ns nr) ▸ tc,(ladderRankUnique lad ls lb) ▸ le'⟩

end IU4102.Native
