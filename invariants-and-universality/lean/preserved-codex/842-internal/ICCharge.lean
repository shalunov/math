import ICPrefix
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C : V}

structure Rules (z w C m g U B p q : V) : Prop where
  cantor : ∀ x, e x C ↔ sub x w
  lm : law z w (bor w C) m
  ig : inj g (box w w) (N w)
  table : bidTable z w C m g p q U
  moves : moves z w g B
  stake : rat z w p q
  pos : p ≠ z
  fits : ∀ r, G m C r → G r p q

def safe (C m n x a b : V) := ∀ c r, cyl C n x c → G m c r → G r a b

namespace ZF
variable (h : ZF z w)
include h

theorem priceExists (lm : law z w (bor w C) m) (ma : bitMatch z n y x)
    (nn : N w n) (nj : succ n j) (sides : twoSides C n x a b) :
    ∃ u v l r, cyl C j a u ∧ cyl C j b v ∧ G m u l ∧ G m v r ∧ prices z w C m y n l r := by
  obtain ⟨u,cu,ku⟩ := h.clopenCyl a (h.nextMem nn nj) C
  obtain ⟨v,cv,kv⟩ := h.clopenCyl b (h.nextMem nn nj) C
  obtain ⟨l,ul⟩ := lm.1.val (h.compactBorel ku.2)
  obtain ⟨r,vr⟩ := lm.1.val (h.compactBorel kv.2)
  exact ⟨u,v,l,r,cu,cv,ul,vr,x,a,b,j,u,v,ma,sides,nj,cu,cv,ul,vr⟩

theorem positiveCharge (rules : Rules z w C m g U B p q)
    (nn : N w n) (px : seq w n x) (py : seq w n y)
    (cl : clean w U B x y n) (ma : bitMatch z n y a) :
    ∃ i j, pending z w g p q x y n i j ∧ rat z w i j ∧ i ≠ z ∧ safe C m n a i j := by
  rcases h.pred nn with rfl|⟨k,nk,kn⟩
  · refine ⟨p,q,.inl ⟨rfl,rfl,rfl⟩,rules.stake,rules.pos,?_⟩
    intro c r cy mr
    exact rules.fits r (h.cylUnique cy (h.cylEmpty C a) ▸ mr)
  have kin := (kn _).mpr (.inr rfl)
  obtain ⟨⟨u,v,i,pu,_,pv,vy,ki,al⟩,⟨i',j,ki',kj,ij⟩⟩ := cl _ kin
  have ii := fn.unique px ki ki' kin
  subst i'
  have ni := (fn.typed px ki).2
  have nj := (fn.typed py kj).2
  obtain ⟨l,r,pr,c,d,o,f,t,s,_,raw,ok,ok',_⟩ := (rules.table _ _ _ _ nk pu pv ni).mp al
  obtain ⟨x',a',b',n',u',v',mx,⟨_,_,xa,xb,na,ib⟩,kn',cu,cv,ul,vr⟩ := pr
  have eq := h.uniqueSucc kn kn'
  subst n'
  have ax : agrees k a x' := by
    intro i ik
    rw [ma i ((kn _).mpr (.inl ik)),mx i ik]
    exact ⟨fun ⟨b,iy,bz⟩ => ⟨b,readSub pv py vy ik iy,bz⟩,
      fun ⟨b,iv,bz⟩ => ⟨b,iv.liftSub vy,bz⟩⟩
  have iff' : e k a ↔ j ≠ z :=
    (ma k kin).trans ⟨fun ⟨_,kd,dz⟩ => fn.unique py kd kj kin ▸ dz,fun jz => ⟨j,kj,jz⟩⟩
  obtain ⟨o',f',t',s',code,sel⟩ := (rules.moves i j ni nj).mp ij
  obtain ⟨eo,ef,et,es⟩ := rawUnique rules.ig code raw
  subst o'; subst f'; subst t'; subst s'
  have same {b u l d r : V} (ab : agrees n a b) (cu : cyl C n b u)
      (ul : G m u l) (cy : cyl C n a d) (dr : G m d r) : r = l := by
    have du : d = u := h.ext fun i => by
      rw [cy,cu]
      exact and_congr_right fun _ => ⟨ab.symm.trans,ab.trans⟩
    subst d
    exact rules.lm.1.unique dr ul (rules.lm.1.typed ul).1
  rcases sel with ⟨jz,on'⟩|⟨jz,tn⟩
  · refine ⟨o,f,.inr ⟨k,i,j,o,f,t,s,kn,ki,kj,raw,.inl ⟨jz,rfl,rfl⟩⟩,raw.1,on',?_⟩
    have aa : agrees n a a' := by
      intro i hin
      rcases (kn i).mp hin with ik|rfl
      · exact (ax.trans xa) i ik
      · exact iff_of_false (fun ka => iff'.mp ka jz) na
    intro d r cy dr
    rw [same aa cu ul cy dr]
    exact ok.resolve_left on'
  · refine ⟨t,s,.inr ⟨k,i,j,o,f,t,s,kn,ki,kj,raw,.inr ⟨jz,rfl,rfl⟩⟩,raw.2.1,tn,?_⟩
    have ab : agrees n a b' := by
      intro i hin
      rcases (kn i).mp hin with ik|rfl
      · exact (ax.trans xb) i ik
      · exact iff_of_true (iff'.mpr jz) ib
    intro d r cy dr
    rw [same ab cv vr cy dr]
    exact ok'.resolve_left tn
end ZF
end IU842
