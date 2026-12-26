import InternalBilinear16410

/-! The actual model-coded triangular group from a genuinely internal
bilinear coupling. All three multiplication coordinates, inverse,
carrier and group laws are produced, rather than assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11500000

namespace IU16410.CentralPool.Heisenberg
open ZFCModel
open SINMetric (product_mem inverse_mem)
variable {M : ZFCModel.{0}}

def triple (M : ZFCModel.{0}) (a b c : M.obj) : M.obj := M.ordered a (M.ordered b c)

private def TripleRead (M : ZFCModel.{0}) (x a b c : M.obj) : Prop :=
  ∃ u, u = M.ordered b c ∧ x = M.ordered a u

private theorem dTriple (M : ZFCModel.{0}) (x a b c : Nat) :
    M.D (fun s => TripleRead M (s x) (s a) (s b) (s c)) := by unfold TripleRead; sets16410

private theorem ternary (x a b c : M.obj) : TripleRead M x a b c ↔ x = triple M a b c :=
  ⟨fun ⟨_,rfl,e⟩ => e,fun e => ⟨_,rfl,e⟩⟩

private theorem triple_inj {a b c x y z : M.obj} (h : triple M a b c = triple M x y z) :
    a = x ∧ b = y ∧ c = z := by
  have e := ordered_inj h
  exact ⟨e.1,ordered_inj e.2⟩

private def Lookup (M : ZFCModel.{0}) (m x y z : M.obj) : Prop :=
  ∃ u, u = M.ordered x y ∧ M.atPair m u z

private theorem dLookup (M : ZFCModel.{0}) (m x y z : Nat) :
    M.D (fun s => Lookup M (s m) (s x) (s y) (s z)) := by unfold Lookup; sets16410

private theorem lookup_iff (G : GroupCode M) {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    Lookup M G.mul x y z ↔ G.prod x y = z := by
  obtain ⟨P,hP,f⟩ := G.binary
  exact ⟨fun ⟨_,rfl,p⟩ => map_at f p,
    fun p => ⟨_,rfl,p ▸ (f.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩⟩

private theorem lookup_eval {A B Z : GroupCode M} {f x y z : M.obj}
    (bi : Bilinear A B Z f) (hx : M.mem x A.carrier) (hy : M.mem y B.carrier) :
    Lookup M f x y z ↔ eval f x y = z := by
  obtain ⟨P,hP,g⟩ := bi.code
  exact ⟨fun ⟨_,rfl,p⟩ => map_at g p,
    fun p => ⟨_,rfl,p ▸ (g.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩⟩

private def Multiply (M : ZFCModel.{0}) (A B Z C q out : M.obj) : Prop :=
  ∃ x y a b c a' b' c' u v w t d, q = M.ordered x y ∧
    TripleRead M x a b c ∧ TripleRead M y a' b' c' ∧ TripleRead M out u v w ∧
    Lookup M A a a' u ∧ Lookup M B b b' v ∧ Lookup M Z c c' t ∧
    Lookup M C a b' d ∧ Lookup M Z t d w

private theorem dMultiply (M : ZFCModel.{0}) (A B Z C q out : Nat) :
    M.D (fun s => Multiply M (s A) (s B) (s Z) (s C) (s q) (s out)) := by
  unfold Multiply
  repeat first | apply dTriple | apply dLookup | apply D.orderedEq | apply D.some | apply D.both

private def Invert (M : ZFCModel.{0}) (A B Z mul f x y : M.obj) : Prop :=
  ∃ a b c u v w c' d, TripleRead M x a b c ∧ TripleRead M y u v w ∧
    M.atPair A a u ∧ M.atPair B b v ∧ M.atPair Z c c' ∧ Lookup M f a b d ∧ Lookup M mul c' d w

private theorem dInvert (M : ZFCModel.{0}) (A B Z mul f x y : Nat) :
    M.D (fun s => Invert M (s A) (s B) (s Z) (s mul) (s f) (s x) (s y)) := by
  unfold Invert
  repeat first | apply dTriple | apply dLookup | apply D.atPair | apply D.some | apply D.both

def Carrier (A B Z : GroupCode M) (P : M.obj) : Prop :=
  ∀ u, M.mem u P ↔ ∃ a b c, M.mem a A.carrier ∧ M.mem b B.carrier ∧ M.mem c Z.carrier ∧
    u = triple M a b c

private theorem carrier_exists (A B Z : GroupCode M) : ∃ P, Carrier A B Z P := by
  obtain ⟨Q,hQ⟩ := M.cartesian B.carrier Z.carrier
  obtain ⟨P,hP⟩ := M.cartesian A.carrier Q
  refine ⟨P,fun u => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨a,u,ha,hu,rfl⟩ := (hP _).mp h
    obtain ⟨b,c,hb,hc,rfl⟩ := (hQ _).mp hu
    exact ⟨a,b,c,ha,hb,hc,rfl⟩
  · rintro ⟨a,b,c,ha,hb,hc,rfl⟩
    exact (hP _).mpr ⟨a,_,ha,(hQ _).mpr ⟨b,c,hb,hc,rfl⟩,rfl⟩

private theorem multiply_map {A B Z : GroupCode M} {f P Q : M.obj}
    (bi : Bilinear A B Z f) (hP : Carrier A B Z P) (hQ : M.Product P P Q) :
    ∃ m, M.Map m Q P ∧
      ∀ a b c a' b' c', M.mem a A.carrier → M.mem b B.carrier → M.mem c Z.carrier →
        M.mem a' A.carrier → M.mem b' B.carrier → M.mem c' Z.carrier →
        M.productAt m (triple M a b c) (triple M a' b' c') =
          triple M (A.prod a a') (B.prod b b') (Z.prod (Z.prod c c') (eval f a b')) := by
  obtain ⟨r,hr⟩ := M.relate Q P (push A.mul (push B.mul (push Z.mul (M.env f))))
    (fun s => Multiply M (s 2) (s 3) (s 4) (s 5) (s 0) (s 1)) (dMultiply M 5 6 7 8 0 1)
  change M.Rel Q P r (Multiply M A.mul B.mul Z.mul f) at hr
  obtain ⟨m,mm,read⟩ := select hr (fun q qQ => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (hQ _).mp qQ
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := (hP x).mp hx
    obtain ⟨a',b',c',ha',hb',hc',rfl⟩ := (hP y).mp hy
    have e := eval_mem bi ha hb'
    exact ⟨_,(hP _).mpr ⟨_,_,_,product_mem A ha ha',product_mem B hb hb',
      product_mem Z (product_mem Z hc hc') e,rfl⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,
      (ternary _ _ _ _).mpr rfl,(ternary _ _ _ _).mpr rfl,(ternary _ _ _ _).mpr rfl,
      (lookup_iff A ha ha').mpr rfl,(lookup_iff B hb hb').mpr rfl,(lookup_iff Z hc hc').mpr rfl,
      (lookup_eval bi ha hb').mpr rfl,(lookup_iff Z (product_mem Z hc hc') e).mpr rfl⟩)
  refine ⟨m,mm,fun a b c a' b' c' ha hb hc ha' hb' hc' => ?_⟩
  obtain ⟨x,y,u,v,w,u',v',w',a0,b0,c0,t,d,exy,ex,ey,eo,l,r,p,k,s⟩ :=
    read _ ((hQ _).mpr ⟨_,_,(hP _).mpr ⟨a,b,c,ha,hb,hc,rfl⟩,(hP _).mpr ⟨a',b',c',ha',hb',hc',rfl⟩,rfl⟩)
  obtain ⟨xa,ya⟩ := ordered_inj exy
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj (xa.trans ((ternary _ _ _ _).mp ex))
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj (ya.trans ((ternary _ _ _ _).mp ey))
  have et := (lookup_iff Z hc hc').mp p
  have ed := (lookup_eval bi ha hb').mp k
  subst t d
  exact ((ternary _ _ _ _).mp eo).trans (by
    rw [(lookup_iff A ha ha').mp l,(lookup_iff B hb hb').mp r,
      (lookup_iff Z (product_mem Z hc hc') (eval_mem bi ha hb')).mp s])

private theorem inverse_map {A B Z : GroupCode M} {f P : M.obj}
    (bi : Bilinear A B Z f) (hP : Carrier A B Z P) :
    ∃ i, M.Map i P P ∧ ∀ a b c, M.mem a A.carrier → M.mem b B.carrier → M.mem c Z.carrier →
      M.app i (triple M a b c) =
        triple M (A.inverse a) (B.inverse b) (Z.prod (Z.inverse c) (eval f a b)) := by
  obtain ⟨r,hr⟩ := M.relate P P (push A.inv (push B.inv (push Z.inv (push Z.mul (M.env f)))))
    (fun s => Invert M (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (dInvert M 5 6 7 8 9 0 1)
  change M.Rel P P r (Invert M A.inv B.inv Z.inv Z.mul f) at hr
  obtain ⟨i,im,read⟩ := select hr (fun p pp => by
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := (hP p).mp pp
    have d := eval_mem bi ha hb
    exact ⟨_,(hP _).mpr ⟨_,_,_,inverse_mem A ha,inverse_mem B hb,product_mem Z (inverse_mem Z hc) d,rfl⟩,
      a,b,c,_,_,_,_,_,(ternary _ _ _ _).mpr rfl,(ternary _ _ _ _).mpr rfl,
      (A.unary.2 _ ha).2,(B.unary.2 _ hb).2,(Z.unary.2 _ hc).2,(lookup_eval bi ha hb).mpr rfl,
      (lookup_iff Z (inverse_mem Z hc) d).mpr rfl⟩)
  refine ⟨i,im,fun a b c ha hb hc => ?_⟩
  obtain ⟨a',b',c',u,v,w,c0,d,e,out,au,bv,cc,k,eq⟩ := read _ ((hP _).mpr ⟨a,b,c,ha,hb,hc,rfl⟩)
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj ((ternary _ _ _ _).mp e)
  have ec : Z.inverse c = c0 := map_at Z.unary cc
  have ed := (lookup_eval bi ha hb).mp k
  subst c0 d
  have ae : A.inverse a = u := map_at A.unary au
  have be : B.inverse b = v := map_at B.unary bv
  exact ((ternary _ _ _ _).mp out).trans (by
    rw [ae,be,(lookup_iff Z (inverse_mem Z hc) (eval_mem bi ha hb)).mp eq])

structure Realization (A B Z : GroupCode M) (f : M.obj) (S : GroupCode M) : Prop where
  carrier : Carrier A B Z S.carrier
  unit : S.id = triple M A.id B.id Z.id
  mul : ∀ a b c a' b' c', M.mem a A.carrier → M.mem b B.carrier → M.mem c Z.carrier →
    M.mem a' A.carrier → M.mem b' B.carrier → M.mem c' Z.carrier →
    S.prod (triple M a b c) (triple M a' b' c') =
      triple M (A.prod a a') (B.prod b b') (Z.prod (Z.prod c c') (eval f a b'))
  inv : ∀ a b c, M.mem a A.carrier → M.mem b B.carrier → M.mem c Z.carrier →
    S.inverse (triple M a b c) =
      triple M (A.inverse a) (B.inverse b) (Z.prod (Z.inverse c) (eval f a b))

theorem realize (A B Z : GroupCode M) (abelian : Abelian Z) {f : M.obj} (bi : Bilinear A B Z f) :
    ∃ S : GroupCode M, Realization A B Z f S := by
  obtain ⟨P,hP⟩ := carrier_exists A B Z
  obtain ⟨Q,hQ⟩ := M.cartesian P P
  obtain ⟨m,mm,mul⟩ := multiply_map bi hP hQ
  obtain ⟨i,im,inv⟩ := inverse_map bi hP
  let unit := triple M A.id B.id Z.id
  have unitP := (hP unit).mpr ⟨_,_,_,A.unit_mem,B.unit_mem,Z.unit_mem,rfl⟩
  have middleAssoc : ∀ x y z, M.mem x P → M.mem y P → M.mem z P →
      M.productAt m (M.productAt m x y) z = M.productAt m x (M.productAt m y z) := by
    intro x y z hx hy hz
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := (hP x).mp hx
    obtain ⟨a',b',c',ha',hb',hc',rfl⟩ := (hP y).mp hy
    obtain ⟨a'',b'',c'',ha'',hb'',hc'',rfl⟩ := (hP z).mp hz
    have lC := product_mem Z (product_mem Z hc hc') (eval_mem bi ha hb')
    have rC := product_mem Z (product_mem Z hc' hc'') (eval_mem bi ha' hb'')
    rw [mul _ _ _ _ _ _ ha hb hc ha' hb' hc',mul _ _ _ _ _ _ ha' hb' hc' ha'' hb'' hc'',
      mul _ _ _ _ _ _ (product_mem A ha ha') (product_mem B hb hb') lC ha'' hb'' hc'',
      mul _ _ _ _ _ _ ha hb hc (product_mem A ha' ha'') (product_mem B hb' hb'') rC,
      assoc A ha ha' ha'',assoc B hb hb' hb'',bi.left _ _ _ ha ha' hb'',bi.right _ _ _ ha hb' hb'',
      center_assoc6 Z abelian hc hc' hc'' (eval_mem bi ha hb') (eval_mem bi ha hb'') (eval_mem bi ha' hb'')]
  have units (x) (hx : M.mem x P) :
      M.productAt m unit x = x ∧ M.productAt m x unit = x := by
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := (hP x).mp hx
    refine ⟨?_,?_⟩
    · unfold unit
      rw [mul _ _ _ _ _ _ A.unit_mem B.unit_mem Z.unit_mem ha hb hc,unitL A ha,unitL B hb,
        unitL Z hc,eval_left_unit bi hb,unitR Z hc]
    · unfold unit
      rw [mul _ _ _ _ _ _ ha hb hc A.unit_mem B.unit_mem Z.unit_mem,
        unitR A ha,unitR B hb,unitR Z hc,eval_right_unit bi ha,unitR Z hc]
  have inverses (x) (hx : M.mem x P) :
      M.productAt m (M.app i x) x = unit ∧ M.productAt m x (M.app i x) = unit := by
    obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := (hP x).mp hx
    have iC := product_mem Z (inverse_mem Z hc) (eval_mem bi ha hb)
    unfold unit
    rw [inv _ _ _ ha hb hc,
      mul _ _ _ _ _ _ (inverse_mem A ha) (inverse_mem B hb) iC ha hb hc,
      mul _ _ _ _ _ _ ha hb hc (inverse_mem A ha) (inverse_mem B hb) iC,
      invL A ha,invL B hb,invR A ha,invR B hb,eval_left_inverse bi ha hb,eval_right_inverse bi ha hb]
    have eM := eval_mem bi ha hb
    have lc : Z.prod (Z.prod (Z.prod (Z.inverse c) (eval f a b)) c) (Z.inverse (eval f a b)) = Z.id := by
      rw [center_swap Z abelian (inverse_mem Z hc) eM hc,invL Z hc,unitL Z eM,invR Z eM]
    have rc : Z.prod (Z.prod c (Z.prod (Z.inverse c) (eval f a b))) (Z.inverse (eval f a b)) = Z.id := by
      rw [← assoc Z hc (inverse_mem Z hc) eM,invR Z hc,unitL Z eM,invR Z eM]
    exact ⟨by rw [lc],by rw [rc]⟩
  let S : GroupCode M := ⟨P,m,unit,i,unitP,⟨Q,hQ,mm⟩,im,middleAssoc,units,inverses⟩
  exact ⟨S,hP,rfl,mul,inv⟩

end IU16410.CentralPool.Heisenberg

#print axioms IU16410.CentralPool.Heisenberg.realize
