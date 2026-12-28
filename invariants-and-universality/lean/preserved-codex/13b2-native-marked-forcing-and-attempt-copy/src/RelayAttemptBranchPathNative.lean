import RelayAttemptBranchLengthNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def AttemptShape (M : ZFCModel.{0}) (S n p g : M.obj) :=
  ∃ a, S = M.ordered n a ∧ a = M.ordered p g

theorem attempt_shape_unique {S n p g n' p' g' : M.obj}
    (e : AttemptShape M S n p g) (e' : AttemptShape M S n' p' g') :
    n = n' ∧ p = p' ∧ g = g' := by
  obtain ⟨a,r,rfl⟩ := e
  obtain ⟨b,t,rfl⟩ := e'
  exact attempt_encoding_unique r t

theorem actual_attempt_shape_maps {O E J π Q S n p g : M.obj}
    (r : ActualAttemptNode M M.omega M.empty O E J π Q S)
    (shape : AttemptShape M S n p g) :
    M.mem n M.omega ∧ M.mem M.empty n ∧ M.Map p n M.omega ∧ M.atPair p M.empty M.empty ∧
    (∀ k l i j, M.mem k l → M.atPair p k i → M.atPair p l j → M.atPair O i j) := by
  obtain ⟨a',p',g',a,en,ep,nw,nn,map,base,legal,_⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := attempt_shape_unique shape ⟨a,en,ep⟩
  exact ⟨nw,nn,map.map,base,legal⟩

theorem actual_attempt_shape_extends {X Y n p g m q f : M.obj}
    (ex : ActualAttemptExtends M X Y) (sx : AttemptShape M X n p g)
    (sy : AttemptShape M Y m q f) :
    M.mem m n ∧ M.sub q p ∧ ∀ i σ τ, M.atPair f i σ → M.atPair g i τ → M.sub σ τ := by
  obtain ⟨n',p',g',m',q',f',a,b,ea,ab,eb,bb,lt,sub,move⟩ := ex
  obtain ⟨rfl,rfl,rfl⟩ := attempt_shape_unique sx ⟨a,ea,ab⟩
  obtain ⟨rfl,rfl,rfl⟩ := attempt_shape_unique sy ⟨b,eb,bb⟩
  exact ⟨lt,sub,move⟩

def AttemptPathRead (M : ZFCModel.{0}) (S k y : M.obj) :=
  ∃ i X n p g, M.atPair S i X ∧ AttemptShape M X n p g ∧ M.atPair p k y

theorem actual_attempt_branch_path {O E J π Q R μ S : M.obj}
    (r : ∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))
    (sm : M.Map S M.omega R) (b : ∀ n, M.mem n M.omega →
      M.atPair μ (M.app S (M.succ n)) (M.app S n)) :
    ∃ p, M.Map p M.omega M.omega ∧ M.app p M.empty = M.empty ∧
      (∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app p k) (M.app p l)) ∧
      ∀ k y, M.atPair p k y ↔ AttemptPathRead M S k y := by
  have nested := actual_attempt_branch_nested r m sm b
  have length := actual_attempt_branch_length r m sm b
  have hit (k : M.obj) (kw : M.mem k M.omega) :
      ∃ y, M.mem y M.omega ∧ AttemptPathRead M S k y := by
    obtain ⟨n,p,g,a,x,y,_,_,_,_,_,_⟩ := r _ (sm.2 _ kw).1
    have shape : AttemptShape M (M.app S k) n p g := ⟨_,x,y⟩
    have pm := (actual_attempt_shape_maps (r _ (sm.2 _ kw).1) shape).2.2.1
    have kn := length _ kw n ⟨p,g,x.trans (congrArg (M.ordered n) y)⟩
    exact ⟨_,(pm.2 _ kn).1,k,_,n,p,g,(sm.2 _ kw).2,shape,(pm.2 _ kn).2⟩
  have wait (i l : M.obj) (iw : M.mem i M.omega) (lw : M.mem l M.omega) :
      ∃ k, M.mem k M.omega ∧ (i = k ∨ M.mem i k) ∧ (l = k ∨ M.mem l k) := by
    rcases M.omega_ord.2.2 _ _ iw lw with eq|lt|gt
    · exact ⟨l,lw,.inl eq,.inl rfl⟩
    · exact ⟨l,lw,.inr lt,.inl rfl⟩
    · exact ⟨i,iw,.inl rfl,.inr gt⟩
  have carry {i k n p g a t f : M.obj} (kw : M.mem k M.omega)
      (le : i = k ∨ M.mem i k) (si : AttemptShape M (M.app S i) n p g)
      (sk : AttemptShape M (M.app S k) a t f) : M.sub p t := by
    rcases le with rfl|lt
    · obtain ⟨_,rfl,_⟩ := attempt_shape_unique si sk
      exact fun _ h => h
    · exact (actual_attempt_shape_extends (nested _ kw _ lt) sk si).2.1
  have together {k l u v : M.obj} (h : AttemptPathRead M S k u) (h' : AttemptPathRead M S l v) :
      ∃ X n p g, ActualAttemptNode M M.omega M.empty O E J π Q X ∧ AttemptShape M X n p g ∧
        M.atPair p k u ∧ M.atPair p l v := by
    obtain ⟨i,X,n,p,g,ix,sx,pu⟩ := h
    obtain ⟨j,Y,a,q,f,jy,sy,qv⟩ := h'
    rw [← map_at sm ix] at sx
    rw [← map_at sm jy] at sy
    obtain ⟨z,zw,iz,jz⟩ := wait i j (pair_domain sm ix).1 (pair_domain sm jy).1
    have zr := r _ (sm.2 _ zw).1
    obtain ⟨c,t,h,b,x,y,_,_,_,_,_,_⟩ := zr
    have sz : AttemptShape M (M.app S z) c t h := ⟨_,x,y⟩
    exact ⟨_,c,t,h,r _ (sm.2 _ zw).1,sz,carry zw iz sx sz _ pu,carry zw jz sy sz _ qv⟩
  have unique {k u v : M.obj} (h : AttemptPathRead M S k u) (h' : AttemptPathRead M S k v) : u = v := by
    obtain ⟨X,n,p,g,xr,sh,a,b⟩ := together h h'
    have pm := (actual_attempt_shape_maps xr sh).2.2.1
    exact (map_at pm a).symm.trans (map_at pm b)
  obtain ⟨p,rr⟩ := M.relate M.omega M.omega (M.env S)
    (fun q => AttemptPathRead M (q 2) (q 0) (q 1))
    (by unfold AttemptPathRead AttemptShape; sets16410)
  change M.Rel M.omega M.omega p (AttemptPathRead M S) at rr
  obtain ⟨pm,pr⟩ := rr.map (fun k kw => by
    obtain ⟨u,uw,hu⟩ := hit _ kw
    exact ⟨u,uw,hu,fun v _ hv => unique hv hu⟩)
  have ew := M.laws.infinity.1.1
  have root : AttemptPathRead M S M.empty M.empty := by
    obtain ⟨n,p,g,a,x,y,_,_,_,r,_,_⟩ := r _ (sm.2 _ ew).1
    exact ⟨M.empty,_,n,p,g,(sm.2 _ ew).2,⟨_,x,y⟩,r⟩
  refine ⟨p,pm,unique (pr _ ew) root,?_,?_⟩
  · intro k l lw kl
    obtain ⟨X,n,q,g,xr,sh,a,b⟩ := together (pr _ (M.omega_ord.1 _ lw _ kl)) (pr _ lw)
    exact (actual_attempt_shape_maps xr sh).2.2.2.2 _ _ _ _ kl a b
  · intro k y
    constructor
    · intro h
      obtain ⟨kw,yw⟩ := pair_domain pm h
      exact (rr.2 _ _ kw yw).mp h
    · intro h
      obtain ⟨i,X,n,p,g,v,sh,pk⟩ := h
      have pm' := (actual_attempt_shape_maps (r _ (pair_domain sm v).2) sh)
      obtain ⟨kn,yw⟩ := pair_domain pm'.2.2.1 pk
      exact (rr.2 _ _ (M.omega_ord.1 _ pm'.1 _ kn) yw).mpr ⟨i,X,n,p,g,v,sh,pk⟩

end IU13B2.Dyadic.InternalTree.Loom
