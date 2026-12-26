import IU4103Queries
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}
variable {o β κ γ : V}

theorem markPrefix (a' : Board w t d z o) (oi : ord i) (xy : agreesBelow i x y)
    (ji : le j i) : marked w w d x j → marked w w d y j := by
  rintro ⟨n,⟨k,v,l⟩,nx⟩
  have s : succ k j := l.elim And.right (fun e => (e.1 rfl).elim)
  have ni := subOfLe oi ji n ((s n).mpr (a'.twice.high _ _ v))
  exact ⟨n,⟨k,v,l⟩,(xy n ni).mp nx⟩

theorem duelPrefix (H : ZF V) (a' : Board w t d z o) (gs : strategy w s)
    (iw : i ∈ w) (xy : agreesBelow i x y) (p : duel w t w d z o s x r)
    (q : duel w t w d z o s y u') (v : val r i n) : val u' i n := by
  have ow := omegaOrd H a'.nat
  have oi := ordMember ow iw
  apply Classical.byContradiction
  intro nv
  obtain ⟨b,sb⟩ := adjunction H i i
  obtain ⟨j,jb,⟨l,vl,no⟩,m⟩ := firstExists H (succOrd oi sb)
    (fun j => ∃ l, val r j l ∧ ¬ val u' j l)
    (ex (both (valF 2 1 0) (.imp (valF 3 1 0) .bot))) (push r (fun _ => u'))
    (by intro; simp only [exS,andS,valS,sat,Not,push]) ⟨i,succMem sb,n,v,nv⟩
  have ji := (sb j).mp jb
  have jw := (typed p.1 vl).1
  obtain ⟨h,k⟩ := pastExists H r j
  have g := pastMaps p.1 (ow.1 j jw) k
  have e : past u' j h := by
    refine pastEq H q.1 g ?_
    intro a ha
    obtain ⟨b,y,bj,_,t'⟩ := g.1 _ ha
    have vv : val u' b y := Classical.byContradiction fun bad' =>
      m b bj ⟨y,⟨a,pastSub k a ha,t'⟩,bad'⟩
    obtain ⟨c,hc,z'⟩ := vv
    exact pairEq H z' t' ▸ hc
  have eq : marked w w d x j ↔ marked w w d y j :=
    ⟨markPrefix a' oi xy ji,markPrefix a' oi (fun b h' => (xy b h').symm) ji⟩
  have ly : reply w t w d z o s y j h l := by
    unfold reply
    rw [← eq]
    exact p.2 j jw h k l vl
  obtain ⟨b,vb⟩ := total q.1 jw
  obtain ⟨_,_,fn⟩ := replyFn a' gs w y j jw h g
  have lb := (fn l (typed p.1 vl).2).mp ly
  have yn := (fn b (typed q.1 vb).2).mp (q.2 _ jw _ e _ vb)
  exact no ((yn.trans lb.symm) ▸ vb)

theorem finiteDependence (H : ZF V) (a' : Board w t d z o) (g : maps f w B)
    (gs : strategy w s) (di : val d n i) (xy : agreesBelow i x y)
    (rx : realizes f w t d z o s U x a) (ry : realizes f w t d z o s U y b) :
    agreesBelow n a b := by
  obtain ⟨_,r,p,u⟩ := rx
  obtain ⟨_,r',p',u'⟩ := ry
  have iw := (typed a'.twice.map di).2
  have it := a'.twice.even _ _ di
  obtain ⟨j,jw,sj⟩ := a'.nat.1.2 i iw
  obtain ⟨l,vl⟩ := total p.1 iw
  obtain ⟨y₁,v₁⟩ := total p.1 jw
  obtain ⟨y₂,v₂⟩ := total p'.1 jw
  obtain ⟨k,⟨kw,ik,c,e,_,st⟩,_⟩ := u _ _ l _ it sj vl v₁
  obtain ⟨k',⟨_,_,c',e',_,st'⟩,_⟩ := u' _ _ l _ it sj (duelPrefix H a' gs iw xy p p' vl) v₂
  obtain ⟨rfl,rfl⟩ := atNodeInj g e e'
  have ow := omegaOrd H a'.nat
  intro m mn
  have mi := subOfLe (ordMember ow iw) (a'.twice.high _ _ di) m mn
  have mk := subOfLe (ordMember ow kw) ik m mi
  exact (st m mk).trans (st' m mk).symm
end IU4103
