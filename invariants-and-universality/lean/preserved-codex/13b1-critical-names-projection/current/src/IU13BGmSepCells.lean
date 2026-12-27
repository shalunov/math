import IU13BGmSepBook

/-! Countable covers by simultaneous length-n prefixes in the two
Cantor coordinates and the Baire coordinate. -/
namespace IU13B.ModelBT.Wadge.Sep
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {X P Y J Z A B C D R S T U V W F G K b t x y f i n m q : M.obj}

def triple (M : ZFCModel.{u}) (z x y f : M.obj) :=
  ∃ p, p = M.ordered x y ∧ z = M.ordered p f

def entry (M : ZFCModel.{u}) (D x y f : M.obj) :=
  M.atPair D (M.ordered x y) f

theorem triple_eq {z : M.obj} (h : triple M z x y f) :
    z = M.ordered (M.ordered x y) f := by
  obtain ⟨_,rfl,rfl⟩ := h
  rfl

theorem triple_same {a d r z : M.obj} (h : triple M z x y f) (k : triple M z a d r) :
    x = a ∧ y = d ∧ f = r := by
  obtain ⟨e,l⟩ := ordered_inj (M := M) ((triple_eq h).symm.trans (triple_eq k))
  obtain ⟨u,v⟩ := ordered_inj (M := M) e
  exact ⟨u,v,l⟩

theorem entry_iff : entry M D x y f ↔ ∃ z, triple M z x y f ∧ M.mem z D := by
  constructor
  · exact fun h => ⟨_,⟨_,rfl,rfl⟩,h⟩
  · rintro ⟨z,h,m⟩
    rw [triple_eq h] at m
    exact m

theorem entry_def (M : ZFCModel.{u}) (D x y f : Nat) :
    M.D (fun s => entry M (s D) (s x) (s y) (s f)) := by
  have h : M.D (fun s => ∃ z, triple M z (s x) (s y) (s f) ∧ M.mem z (s D)) := by
    unfold triple
    int16410
  exact h.congr (fun _ => entry_iff.symm)

structure Space (M : ZFCModel.{u}) (P Y X : M.obj) : Prop where
  sq : M.Product (M.power M.omega) (M.power M.omega) P
  seq : Baire M Y
  carrier : M.Product P Y X

theorem Space.exists_entry {z : M.obj} (p : Space M P Y X) (h : M.mem z X) :
    ∃ x y f, real M x ∧ real M y ∧ M.Map f M.omega M.omega ∧ triple M z x y f := by
  obtain ⟨q,f,hq,hf,rfl⟩ := (p.carrier _).mp h
  obtain ⟨x,y,hx,hy,rfl⟩ := (p.sq _).mp hq
  exact ⟨x,y,f,hx,hy,(p.seq _).mp hf,_,rfl,rfl⟩

theorem Space.members (p : Space M P Y X) (h : entry M X x y f) :
    real M x ∧ real M y ∧ M.Map f M.omega M.omega := by
  obtain ⟨a,d,r,u,v,k,s⟩ := p.exists_entry h
  obtain ⟨rfl,rfl,rfl⟩ := triple_same s (show triple M _ x y f from ⟨_,rfl,rfl⟩)
  exact ⟨u,v,k⟩

def block (M : ZFCModel.{u}) (w n j z : M.obj) :=
  ∃ x y f a d r, triple M z x y f ∧ triple M j a d r ∧
    part M n x a ∧ part M n y d ∧ M.Map r n w ∧ M.sub r f

def constantOn (M : ZFCModel.{u}) (n D : M.obj) :=
  ∀ x y f x' y' f', entry M D x y f → entry M D x' y' f' →
    same M n x x' ∧ same M n y y' ∧ extendsAt M n f f'

def stabilizes (M : ZFCModel.{u}) (F : M.obj) :=
  ∀ n, M.mem n M.omega → ∃ D, M.mem D F ∧ constantOn M n D

theorem prefix_constant {j : M.obj} (p : Space M P Y X) (h : M.sub D X)
    (r : ∀ z, M.mem z D → block M M.omega n j z) : constantOn M n D := by
  intro x y f x' y' f' u v
  obtain ⟨_,_,_,a,d,c,t,s,g,l,m,k⟩ := r _ u
  obtain ⟨_,_,_,_,_,_,t',s',g',l',_,k'⟩ := r _ v
  obtain ⟨rfl,rfl,rfl⟩ := triple_same (show triple M _ x y f from ⟨_,rfl,rfl⟩) t
  obtain ⟨rfl,rfl,rfl⟩ := triple_same (show triple M _ x' y' f' from ⟨_,rfl,rfl⟩) t'
  obtain ⟨rfl,rfl,rfl⟩ := triple_same s s'
  have b := (p.members (h _ u)).2.2
  have b' := (p.members (h _ v)).2.2
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact ⟨fun e => ((g' _).mp ((g _).mpr ⟨hi,e⟩)).2,
      fun e => ((g _).mp ((g' _).mpr ⟨hi,e⟩)).2⟩
  · intro i hi
    exact ⟨fun e => ((l' _).mp ((l _).mpr ⟨hi,e⟩)).2,
      fun e => ((l _).mp ((l' _).mpr ⟨hi,e⟩)).2⟩
  · intro i hi
    have q := (m.2 _ hi).2
    exact (map_at b (k _ q)).trans (map_at b' (k' _ q)).symm

theorem count_prefixes (p : Space M P Y X) :
    ∃ J, M.AtMost J M.omega ∧ ∀ n, M.mem n M.omega → ∀ z, M.mem z X →
      ∃ j, M.mem j J ∧ block M M.omega n j z := by
  obtain ⟨D,d,l⟩ := short_reals M
  obtain ⟨C,w,c⟩ := count_words M
  obtain ⟨Q,q⟩ := M.cartesian D D
  obtain ⟨J,k⟩ := M.cartesian Q C
  refine ⟨J,count_product k (count_product q d d) c,?_⟩
  intro n hn z hz
  obtain ⟨x,y,f,_,_,hf,t⟩ := p.exists_entry hz
  obtain ⟨a,_,h⟩ := truncate hn x
  obtain ⟨b,_,g⟩ := truncate hn y
  obtain ⟨u,e,v⟩ := restrict_map hf (M.omega_ord.1 _ hn)
  have i := (l _).mpr ⟨n,hn,show M.sub a n from fun _ m => ((h _).mp m).1⟩
  have j := (l _).mpr ⟨n,hn,show M.sub b n from fun _ m => ((g _).mp m).1⟩
  exact ⟨_,(k _).mpr ⟨_,_,(q _).mpr ⟨a,b,i,j,rfl⟩,(w _).mpr ⟨n,hn,e⟩,rfl⟩,
    x,y,f,a,b,u,t,⟨_,rfl,rfl⟩,h,g,e,v⟩

theorem prefix_book (p : Space M P Y X) :
    ∃ K, Book M M.omega X K ∧ ∀ F, Linked M X F → Hits M K F → stabilizes M F := by
  obtain ⟨J,k,r⟩ := count_prefixes p
  obtain ⟨I,q⟩ := M.cartesian M.omega J
  obtain ⟨R,h⟩ := M.relate I X (M.env M.omega)
    (fun s => ∃ n j, s 0 = M.ordered n j ∧ block M (s 2) n j (s 1))
    (by unfold block triple part; sets16410)
  change M.Rel I X R (fun v z => ∃ n j, v = M.ordered n j ∧ block M M.omega n j z) at h
  obtain ⟨K,b,l⟩ := requirements (X := X) (R := R) k (fun n hn z hz => by
    obtain ⟨j,hj,e⟩ := r _ hn _ hz
    exact ⟨j,hj,_,rfl,(h.2 _ _ ((q _).mpr ⟨n,j,hn,hj,rfl⟩) hz).mpr ⟨n,j,rfl,e⟩⟩)
  refine ⟨K,b,?_⟩
  intro F link hit n hn
  obtain ⟨D,j,d,m,s⟩ := l _ hit n hn
  refine ⟨D,d,prefix_constant (j := j) p (link.2.1 _ d) ?_⟩
  intro z hz
  obtain ⟨_,rfl,o⟩ := s _ hz
  obtain ⟨_,_,eq,e⟩ := (h.2 _ _ ((q _).mpr ⟨n,j,hn,m,rfl⟩) (link.2.1 _ d _ hz)).mp o
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  exact e

end IU13B.ModelBT.Wadge.Sep
