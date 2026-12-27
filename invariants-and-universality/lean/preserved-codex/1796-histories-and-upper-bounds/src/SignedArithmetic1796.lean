import ArithmeticRelations1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S z t v r f : M.obj} {a b c d : MagnitudeCut s}

def AddWitness (M : ZFCModel.{0}) (Q R O I f z t v : M.obj) :=
  ∃ a b c d u w, PartCode M Q R O I z a b ∧ PartCode M Q R O I t c d ∧
    Mult M f a c u ∧ Mult M f b d w ∧ RepCode M Q R O I f v u w

def MulWitness (M : ZFCModel.{0}) (Q R O I f g z t v : M.obj) :=
  ∃ a b c d i j k l u w, PartCode M Q R O I z a b ∧ PartCode M Q R O I t c d ∧
    Mult M g a c i ∧ Mult M g b d j ∧ Mult M g a d k ∧ Mult M g b c l ∧
    Mult M f i j u ∧ Mult M f k l w ∧ RepCode M Q R O I f v u w

theorem sum_witness (h : Represents z a b) (k : Represents t c d)
    (w : AddWitness M s.Q s.R M.empty M.one s.f z t v) : Represents v (a+c) (b+d) := by
  obtain ⟨_,_,_,_,u,w,p,q,x,y,v'⟩ := w
  obtain ⟨i,j,rfl,rfl,e⟩ := (part_code s).mp p
  obtain ⟨l,m,rfl,rfl,g⟩ := (part_code s).mp q
  obtain rfl := (val_plus _ _).mp x
  obtain rfl := (val_plus _ _).mp y
  have f1 := h.cross e.rep
  have f2 := k.cross g.rep
  exact ((rep_code (i+l) (j+m)).mp v').transfer (by grind)

theorem mul_witness (h : Represents z a b) (k : Represents t c d)
    (w : MulWitness M s.Q s.R M.empty M.one s.f s.g z t v) :
    Represents v (a*c+b*d) (a*d+b*c) := by
  obtain ⟨_,_,_,_,i,j,l,m,u,w,p,q,x,y,x',y',u',w',v'⟩ := w
  obtain ⟨a',b',rfl,rfl,e⟩ := (part_code s).mp p
  obtain ⟨c',d',rfl,rfl,g⟩ := (part_code s).mp q
  obtain rfl := (val_product _ _).mp x
  obtain rfl := (val_product _ _).mp y
  obtain rfl := (val_product _ _).mp x'
  obtain rfl := (val_product _ _).mp y'
  obtain rfl := (val_plus _ _).mp u'
  obtain rfl := (val_plus _ _).mp w'
  have f1 := h.cross e.rep
  have f2 := k.cross g.rep
  exact ((rep_code (a'*c'+b'*d') (a'*d'+b'*c')).mp v').transfer (by grind)

def SignedAddition (s : ScalarSystem M) (S r : M.obj) :=
  SignedOp M S r ∧ ∀ z t (a b c d : MagnitudeCut s), Represents z a b → Represents t c d →
    Represents (joinVal M r z t) (a+c) (b+d)

def SignedProduct (s : ScalarSystem M) (S r : M.obj) :=
  SignedOp M S r ∧ ∀ z t (a b c d : MagnitudeCut s), Represents z a b → Represents t c d →
    Represents (joinVal M r z t) (a*c+b*d) (a*d+b*c)

theorem signed_addition (s : ScalarSystem M) (l : SignedLine M s.Q s.R S) :
    ∃ r, SignedAddition s S r := by
  obtain ⟨V,p⟩ := M.cartesian S S
  obtain ⟨_,k⟩ := M.relate V S (push s.Q (push s.R (push M.empty (push M.one (M.env s.f)))))
    (fun v => ∃ x y, v 0 = M.ordered x y ∧ AddWitness M (v 2) (v 3) (v 4) (v 5) (v 6) x y (v 1))
    (by unfold AddWitness RepCode PartCode Mult; sets16410)
  obtain ⟨r,m,h⟩ := signed_binary (p := AddWitness M s.Q s.R M.empty M.one s.f) p k (by
    intro _ _ hx hy
    obtain ⟨a,b,u⟩ := parts_of s l hx
    obtain ⟨c,d,w⟩ := parts_of s l hy
    obtain ⟨z,e⟩ := represent (a+c) (b+d)
    exact ⟨z,e.mem l,_,_,_,_,_,_,u.coded,w.coded,(val_plus a c).mpr rfl,
      (val_plus b d).mpr rfl,(rep_code _ _).mpr e⟩)
  exact ⟨r,m,fun _ _ _ _ _ _ v w => sum_witness v w (h _ _ (v.mem l) (w.mem l))⟩

theorem signed_product (s : ScalarSystem M) (l : SignedLine M s.Q s.R S) :
    ∃ r, SignedProduct s S r := by
  obtain ⟨V,p⟩ := M.cartesian S S
  obtain ⟨_,k⟩ := M.relate V S
    (push s.Q (push s.R (push M.empty (push M.one (push s.f (M.env s.g))))))
    (fun v => ∃ x y, v 0 = M.ordered x y ∧ MulWitness M (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) x y (v 1))
    (by unfold MulWitness RepCode PartCode Mult; sets16410)
  obtain ⟨r,m,h⟩ := signed_binary (p := MulWitness M s.Q s.R M.empty M.one s.f s.g) p k (by
    intro _ _ hx hy
    obtain ⟨a,b,u⟩ := parts_of s l hx
    obtain ⟨c,d,w⟩ := parts_of s l hy
    obtain ⟨z,e⟩ := represent (a*c+b*d) (a*d+b*c)
    exact ⟨z,e.mem l,_,_,_,_,_,_,_,_,_,_,u.coded,w.coded,(val_product a c).mpr rfl,
      (val_product b d).mpr rfl,(val_product a d).mpr rfl,(val_product b c).mpr rfl,
      (val_plus _ _).mpr rfl,(val_plus _ _).mpr rfl,(rep_code _ _).mpr e⟩)
  exact ⟨r,m,fun _ _ _ _ _ _ v w => mul_witness v w (h _ _ (v.mem l) (w.mem l))⟩

end IU1796.History
