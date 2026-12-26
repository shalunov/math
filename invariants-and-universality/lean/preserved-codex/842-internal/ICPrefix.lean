import ICPrice
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C : V}
def binary (z t y : V) := ∀ i b, G y i b → b = z ∨ b = t
def firstNode (z w U B T t i a x y : V) :=
  seq w i x ∧ seq w i y ∧ bitMatch z i y a ∧ binary z t y ∧ clean w U B x y i ∧
    followI w T x y i

namespace ZF
variable (h : ZF z w)
include h

theorem partSeq (px : seq w j x) (nj : N w j) (ij : e i j) :
    ∃ a, seq w i a ∧ sub a x := by
  obtain ⟨u,pu,xu⟩ := h.lengthen px nj
  obtain ⟨a,⟨pa,au⟩,_⟩ := h.restrictSeq u pu (h.natSub nj _ ij)
  exact ⟨a,pa,h.seqBetween pa px pu au xu (h.transNat nj _ ij)⟩

omit h in
theorem readSub (pu : seq w i u) (px : seq w j x)
    (ux : sub u x) (ki : e k i) (ka : G x k a) : G u k a := by
  obtain ⟨b,kb⟩ := fn.val pu ki
  exact fn.unique px (kb.liftSub ux) ka (fn.typed px ka).1 ▸ kb

theorem prefixClean (nj : N w j) (ij : e i j) (px : seq w j x) (py : seq w j y)
    (pu : seq w i u) (pv : seq w i v) (ux : sub u x) (vy : sub v y)
    (ok : clean w U B x y j) : clean w U B u v i := by
  have ni := h.natSub nj _ ij
  intro k ki
  obtain ⟨⟨r,s,a,pr,rx,ps,sy,ka,bid'⟩,⟨a',b,ka',kb,ab⟩⟩ := ok _ (h.transNat nj i ij k ki)
  have si := h.transNat ni k ki
  exact ⟨⟨r,s,a,pr,h.seqBetween pr pu px rx ux si,ps,h.seqBetween ps pv py sy vy si,
    readSub pu px ux ki ka,bid'⟩,a',b,readSub pu px ux ki ka',readSub pv py vy ki kb,ab⟩

theorem prefixFirst (nj : N w j) (ij : e i j) (node : firstNode z w U B T t j a x y) :
    ∃ u v, firstNode z w U B T t i a u v := by
  obtain ⟨px,py,ma,bin,ok,fl⟩ := node
  obtain ⟨u,pu,ux⟩ := h.partSeq px nj ij
  obtain ⟨v,pv,vy⟩ := h.partSeq py nj ij
  refine ⟨u,v,pu,pv,?_,fun _ _ kb => bin _ _ (kb.liftSub vy),
    h.prefixClean nj ij px py pu pv ux vy ok,?_⟩
  · intro k ki
    rw [ma k (h.transNat nj _ ij k ki)]
    exact ⟨fun ⟨b,kb,bz⟩ => ⟨b,readSub pv py vy ki kb,bz⟩,
      fun ⟨b,kb,bz⟩ => ⟨b,kb.liftSub vy,bz⟩⟩
  · intro k ki
    obtain ⟨b,c,pb,by',bc,kc⟩ := fl _ (h.transNat nj _ ij k ki)
    exact ⟨b,c,pb,h.seqBetween pb pv py by' vy (h.transNat (h.natSub nj _ ij) k ki),
      bc,readSub pu px ux ki kc⟩

theorem canonical (nt : N w t) (tz : t ≠ z) (aw : sub a w) :
    ∃ y, play w y ∧ binary z t y ∧ bits z y a := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨y,py,defn⟩ := h.graph w w
    (fun i b => (e i a ∧ b = t) ∨ (¬ e i a ∧ b = z)) (by fm) (by
      intro i _
      by_cases ia : e i a
      · exact ⟨t,⟨nt,.inl ⟨ia,rfl⟩⟩,fun _ u => (u.2.resolve_right fun t => t.1 ia).2⟩
      · exact ⟨z,⟨h.zero,.inr ⟨ia,rfl⟩⟩,fun _ u => (u.2.resolve_left fun t => ia t.1).2⟩)
  refine ⟨y,py,fun i b ib => (((defn _ _).mp ib).2.2.imp And.right And.right).symm,?_⟩
  intro i
  exact ⟨fun ia => ⟨t,(defn _ _).mpr ⟨aw _ ia,nt,.inl ⟨ia,rfl⟩⟩,tz⟩,
    fun ⟨_,ib,bz⟩ => (((defn _ _).mp ib).2.2.resolve_right fun t => bz t.2).1⟩

theorem prefixBinary (pu : seq w i u) (py : play w y) (ni : N w i)
    (bu : binary z t u) (by' : binary z t y) (mu : bitMatch z i u a) (my : bits z y a) :
    sub u y := by
  apply h.relSub pu.1
  intro k b kb
  have ki := (fn.typed pu kb).1
  have nk := h.natSub ni _ ki
  obtain ⟨c,kc⟩ := fn.val py nk
  have eq : b = z ↔ c = z := by
    constructor
    · intro bz
      by_contra cz
      obtain ⟨r,kr,rz⟩ := (mu k ki).mp ((my k).mpr ⟨c,kc,cz⟩)
      exact rz ((fn.unique pu kr kb ki).trans bz)
    · intro cz
      by_contra bz
      obtain ⟨r,kr,rz⟩ := (my k).mp ((mu k ki).mpr ⟨b,kb,bz⟩)
      exact rz ((fn.unique py kr kc nk).trans cz)
  have bc : b = c := by
    by_cases bz : b = z
    · exact bz.trans (eq.mp bz).symm
    · exact ((bu _ _ kb).resolve_left bz).trans ((by' _ _ kc).resolve_left (mt eq.mpr bz)).symm
  exact bc.symm ▸ kc

omit h in
theorem matchNext (py : seq w i y) (ij : succ i j)
    (ma : bitMatch z i y a) (ab : agrees i a b) (pv : seq w j v)
    (yv : sub y v) (ic : G v i c) (side : e i b ↔ c ≠ z) : bitMatch z j v b := by
  intro k kj
  rcases (ij _).mp kj with ki|rfl
  · rw [← ab k ki,ma k ki]
    exact ⟨fun ⟨d,kd,dz⟩ => ⟨d,kd.liftSub yv,dz⟩,
      fun ⟨d,kd,dz⟩ => ⟨d,readSub py pv yv ki kd,dz⟩⟩
  · rw [side]
    exact ⟨fun cz => ⟨c,ic,cz⟩,fun ⟨_,kd,dz⟩ => fn.unique pv kd ic kj ▸ dz⟩

theorem firstExtend (_ni : N w i) (ij : succ i j) (node : firstNode z w U B T t i a x y)
    (ok : allowed U x y p) (yp : G T y p) (np : N w p)
    (nc : N w c) (bc : c = z ∨ c = t) (pc : G B p c)
    (ab : agrees i a b) (side : e i b ↔ c ≠ z) :
    ∃ u v, firstNode z w U B T t j b u v ∧ G u i p ∧ G v i c := by
  obtain ⟨fx,fy,ma,by',cl,fl⟩ := node
  obtain ⟨u,⟨fu,xu,ip⟩,_⟩ := h.append fx ij np
  obtain ⟨v,⟨fv,yv,ic⟩,_⟩ := h.append fy ij nc
  refine ⟨u,v,⟨fu,fv,matchNext fy ij ma ab fv yv ic side,?_,
    cl.extend ij fx fy xu yv ip ic ok pc,?_⟩,ip,ic⟩
  · intro k d kd
    rcases (ij _).mp (fn.typed fv kd).1 with ki|rfl
    · exact by' _ _ (readSub fy fv yv ki kd)
    · exact fn.unique fv ic kd (fn.typed fv kd).1 ▸ bc
  · intro k kj
    rcases (ij _).mp kj with ki|rfl
    · obtain ⟨r,s,pr,ry,rs,ks⟩ := fl _ ki
      exact ⟨r,s,pr,ry.trans yv,rs,ks.liftSub xu⟩
    · exact ⟨y,p,fy,yv,yp,ip⟩
end ZF
end IU842
