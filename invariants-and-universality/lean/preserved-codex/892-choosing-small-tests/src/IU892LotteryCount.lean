import IU892Overwrite
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

/-- Record the displaced color. The inserted marker identifies which
usable position was changed, even when tests have repeated entries. -/
theorem one_mark (Z : ZF X) (hF : PowerOf F T H)
    (hf : MapTo f a F) (inj : InjectiveOn f)
    (hg : MapTo g b T) (gi : InjectiveOn g) (zh : z ∈ₘ H)
    (miss : ∀ i p j x, Get f i p → Get g j x → ¬ Get p x z)
    (hU : ProductOf U a b) (hV : ProductOf V F H) : Emb U V := by
  obtain ⟨r,m,e⟩ := Z.makeMap U V (fun v => ∃ i j p x y l,
    OP (v fstV) i j ∧ Get (v (par f)) i p ∧ Get (v (par g)) j x ∧ Get p x y ∧
    Overwrite l p x (v (par z)) (v (par T)) (v (par H)) ∧ OP (v sndV) l y)
    (by apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.ex
        apply D.conj; apply D.OP; apply D.conj; apply D.Get; apply D.conj; apply D.Get
        apply D.conj; apply D.Get; apply D.conj; apply overwriteD; apply D.OP)
    (by intro u hu
        obtain ⟨i,j,t,k,o⟩ := (hU _).mp hu
        obtain ⟨p,v⟩ := hf.total t
        obtain ⟨x,q⟩ := hg.total k
        have hp := (hF _).mp (hf.range v)
        obtain ⟨y,w⟩ := hp.total (hg.range q)
        obtain ⟨l,a,s⟩ := overwrite Z hp (hg.range q) zh
        obtain ⟨b,d⟩ := Z.op l y
        refine ⟨b,⟨hV.get ((hF _).mpr a.1) (hp.range w) d,i,j,p,x,y,l,o,v,q,w,a,d⟩,?_⟩
        rintro b' ⟨_,i',j',p',x',y',l',o',v',q',w',a',d'⟩
        obtain ⟨rfl,rfl⟩ := o'.inj o
        obtain rfl := hf.single v' v
        obtain rfl := hg.single q' q
        obtain rfl := hp.single w' w
        obtain rfl := s _ a'
        exact Z.uniqOp d' d)
  change ∀ u v, Get r u v → ∃ i j p x y l, OP u i j ∧ Get f i p ∧ Get g j x ∧ Get p x y ∧
    Overwrite l p x z T H ∧ OP v l y at e
  refine ⟨r,m,?_⟩
  intro u u' v s t
  obtain ⟨i,j,p,x,y,l,o,h,q,k,a,d⟩ := e u v s
  obtain ⟨i',j',p',x',y',l',o',h',q',k',a',d'⟩ := e u' v t
  obtain ⟨rfl,rfl⟩ := d.inj d'
  have hp := (hF _).mp (hf.range h)
  have eq : x' = x := by
    by_contra ne
    obtain ⟨b,bx⟩ := hp.total (hg.range q')
    exact miss i p j' x' h q' ((a.2.2 x' ne _ _ bx a'.2.1) ▸ bx)
  subst x'
  obtain rfl := recover Z hp ((hF _).mp (hf.range h')) k k' a a'
  obtain rfl := inj _ _ _ h h'
  obtain rfl := gi _ _ _ q q'
  exact Z.uniqOp o o'

theorem miss_bound {l m n q : N B} (hF : PowerOf F T H) (all : CardAs n.v F)
    (ch : CardAs q.v H) (hf : MapTo f a F) (inj : InjectiveOn f) (ca : CardAs l.v a)
    (hg : MapTo g m.v T) (gi : InjectiveOn g) (zh : z ∈ₘ H)
    (miss : ∀ i p j x, Get f i p → Get g j x → ¬ Get p x z) :
    times l m ≤ times n q := by
  obtain ⟨U,u⟩ := Z.product a m.v
  obtain ⟨V,v⟩ := Z.product F H
  exact cards_le Z hw (cards_times Z hw l m ca (card_identity Z _) u)
    (cards_times Z hw n q all ch v) (one_mark Z hF hf inj hg gi zh miss u v)

#print axioms miss_bound
end IU892Transfer
