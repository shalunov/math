import IU4101InternalMaskForcing
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4101CodedForce
universe u
variable {V : Type u} [Membership V V]

def PartialFirst (q x n : V) : Prop :=
  val q n x ∧ ∀ k : V, k ∈ n → ¬ val q k x

theorem partial_first_exists (H : ZF V) {A q x l : V}
    (ol : ord l) (m : maps q l A) (present : ∃ n : V, val q n x) :
    ∃ n, PartialFirst q x n := by
  obtain ⟨W,hW⟩ := sep H l (fun n => val q n x) (valF 1 0 2)
    (push q fun _ => x) (by intros; simp only [valS,push])
  obtain ⟨n,v⟩ := present
  obtain ⟨i,iw,first⟩ := H.2.1 W (fun e =>
    e n ((hW n).mpr ⟨(typed m v).1,v⟩))
  obtain ⟨il,ix⟩ := (hW i).mp iw
  exact ⟨i,ix,fun j ji jx => first j ji ((hW j).mpr ⟨ol.1 i il j ji,jx⟩)⟩

theorem partial_first_refine {A q r l x n : V}
    (ol : ord l) (m : maps q l A) (incl : sub q r)
    (det : ∀ k y z : V, val r k y → val r k z → y = z)
    (first : PartialFirst q x n) : PartialFirst r x n := by
  refine ⟨valSub incl first.1,?_⟩
  intro j jn jx
  obtain ⟨y,jy⟩ := total m (ol.1 n (typed m first.1).1 j jn)
  exact first.2 j jn (det j y x (valSub incl jy) jx ▸ jy)

def PathDigitAtom (b : Prop) (k n m p q : V) :=
  ∃ v x t : V, val p k v ∧ val v n x ∧ PartialFirst q x t ∧ (t = m ↔ b)

theorem path_digit_refine {w A k n m p q r s : V} (H : ZF V) (hw : omega w)
    (pq : sub p r) (qs : sub q s) (qleg : Condition w A q) (sleg : Condition w A s)
    {b : Prop} (hit : PathDigitAtom b k n m p q) : PathDigitAtom b k n m r s := by
  obtain ⟨l,lw,qg⟩ := qleg
  obtain ⟨_,_,sg⟩ := sleg
  obtain ⟨v,x,t,pv,vx,first,signed⟩ := hit
  exact ⟨v,x,t,valSub pq pv,vx,partial_first_refine (ordMember (omegaOrd H hw) lw) qg qs
    (fun _ _ _ a' b' => unique sg a' b') first,signed⟩

theorem path_digit_dense (H : ZF V) {w K A k n m p q filler : V}
    (hw : omega w) (kw : k ∈ w) (nw : n ∈ w) (fill : filler ∈ K)
    (pg : Condition w K p) (qg : Condition w A q)
    (legal : ∀ b : V, b ∈ K → maps b w A) :
    ∃ r s, Condition w K r ∧ Condition w A s ∧ sub p r ∧ sub q s ∧
      (PathDigitAtom True k n m r s ∨ PathDigitAtom False k n m r s) := by
  classical
  obtain ⟨r,rl,pr,b,rb⟩ := dense_domain H hw pg kw fill
  have ⟨_,_,rg⟩ := rl
  have bm := legal b (typed rg rb).2
  obtain ⟨x,bx⟩ := total bm nw
  obtain ⟨s,sl,qs,t,_,sx⟩ := dense_range H hw qg (typed bm bx).2
  have ⟨l,lw,sg⟩ := sl
  obtain ⟨first,ft⟩ := partial_first_exists H (ordMember (omegaOrd H hw) lw) sg ⟨t,sx⟩
  refine ⟨r,s,rl,sl,pr,qs,?_⟩
  by_cases h : first = m
  · exact .inl ⟨b,x,first,rb,bx,ft,⟨fun _ => trivial,fun _ => h⟩⟩
  · exact .inr ⟨b,x,first,rb,bx,ft,⟨h,False.elim⟩⟩


theorem product_realized_path_digit {w A K P Q W G F f g s k v z n m : V}
    (H : ZF V) (hw : omega w)
    (order : ∀ t u : V, Below G t u ↔ ProductBelow P Q t u)
    (fil : DirectedFilter W G F)
    (prod : ∀ t : V, t ∈ W ↔ ProductRow P Q t)
    (qName : ∀ q : V, q ∈ Q ↔ Condition w A q)
    (fm : maps f w K) (fv : val f k v)
    (fread : ∀ i x : V, val f i x ↔ ∃ t p q : V, t ∈ F ∧ pair t p q ∧ val p i x)
    (gread : ∀ i x : V, val g i x ↔ ∃ t p q : V, t ∈ F ∧ pair t p q ∧ val q i x)
    (selector : ∀ x t : V, val s x t ↔ x ∈ A ∧ FirstReadback g w x t)
    (track : SectionTrack w A s v z) :
    val z n m ↔ ∃ t p q : V, t ∈ F ∧ pair t p q ∧ PathDigitAtom True k n m p q := by
  have legality (u p q : V) (uf : u ∈ F) (pq : pair u p q) : Condition w A q := by
    obtain ⟨p',q',_,hq,eq⟩ := (prod u).mp (fil.1 u uf)
    exact (pairInj eq pq).2 ▸ (qName q').mp hq
  constructor
  · intro zn
    obtain ⟨x,vn,sm⟩ := (track.2.2 n m).mp zn
    obtain ⟨_,_,gmx,least⟩ := (selector x m).mp sm
    obtain ⟨t,p,q,tf,tp,pv⟩ := (fread k v).mp fv
    obtain ⟨u,p',q',uf,up,qx⟩ := (gread m x).mp gmx
    obtain ⟨h,hf,ht,hu⟩ := fil.2 t u tf uf
    obtain ⟨a,b,p1,q1,_,_,_,_,hp,tp',p1a,_⟩ := (order h t).mp ht
    obtain ⟨a',b',p2,q2,_,_,_,_,hp',up',_,q2b⟩ := (order h u).mp hu
    obtain ⟨rfl,rfl⟩ := pairInj tp tp'
    obtain ⟨rfl,rfl⟩ := pairInj up up'
    obtain ⟨rfl,rfl⟩ := pairInj hp hp'
    exact ⟨h,a,b,hf,hp,v,x,m,valSub p1a pv,vn,
      ⟨valSub q2b qx,fun j jm bx => least j jm ((gread j x).mpr ⟨h,a,b,hf,hp,bx⟩)⟩,
      ⟨fun _ => trivial,fun _ => rfl⟩⟩
  · rintro ⟨t,p,q,tf,tp,v',x,first,pv,vn,qa,eq⟩
    have vf := (fread k v').mpr ⟨t,p,q,tf,tp,pv⟩
    have e := unique fm vf fv
    subst v'
    have e := eq.mpr trivial
    subst first
    obtain ⟨l,lw,qg⟩ := legality t p q tf tp
    have ml := (typed qg qa.1).1
    have gs := (gread m x).mpr ⟨t,p,q,tf,tp,qa.1⟩
    have sm : val s x m := by
      refine (selector x m).mpr ⟨(typed track.2.1 vn).2,((omegaOrd H hw).1 l lw m ml),gs,?_⟩
      intro j jm jx
      obtain ⟨y,jy⟩ := total qg ((ordMember (omegaOrd H hw) lw).1 m ml j jm)
      -- Graph functionality of the whole collapsed enumeration, not a compatibility assumption.
      have xy : y = x := by
        obtain ⟨u,p',q',uf,up,qx⟩ := (gread j x).mp jx
        obtain ⟨r,rf,rt,ru⟩ := fil.2 t u tf uf
        obtain ⟨a,b,p1,q1,_,_,_,_,rp,tp',_,q1b⟩ := (order r t).mp rt
        obtain ⟨a',b',p2,q2,_,_,_,_,rp',up',_,q2b⟩ := (order r u).mp ru
        obtain ⟨rfl,rfl⟩ := pairInj tp tp'
        obtain ⟨rfl,rfl⟩ := pairInj up up'
        obtain ⟨rfl,rfl⟩ := pairInj rp rp'
        obtain ⟨_,_,br⟩ := legality r a b rf rp
        exact unique br (valSub q1b jy) (valSub q2b qx)
      exact qa.2 j jm (xy ▸ jy)
    exact (track.2.2 n m).mpr ⟨x,vn,sm⟩

end IU4101InternalCollapse
