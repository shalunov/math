import SharpActualEMRegisterRun

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {N Z H F Z' Words WordStock : V.obj}

/-- The exact register alphabet, without adding a distinguished seed
when the seed set is empty. -/
theorem sharp_actual_em_register_alphabet (V : ZFCModel.{0}) (N Z : V.obj) :
    ∃ K, sharpTermTaggedWord V K N Z := by
  have tagged (a X : V.obj) : ∃ L, ∀ p, V.mem p L ↔ ∃ x, V.mem x X ∧ p = V.ordered a x := by
    obtain ⟨L,pl⟩ := V.cartesian (V.singleton a) X
    refine ⟨L,fun p => (pl p).trans ?_⟩
    constructor
    · rintro ⟨b,x,hb,xx,rfl⟩
      rcases (V.laws.pair_spec _ _ _).mp hb with rfl|rfl <;> exact ⟨x,xx,rfl⟩
    · exact fun ⟨x,xx,e⟩ => ⟨_,_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),xx,e⟩
  obtain ⟨L,l⟩ := tagged V.empty N
  obtain ⟨R,r⟩ := tagged (V.succ V.empty) Z
  refine ⟨V.sUnion (V.pair L R),fun p => ?_⟩
  rw [V.laws.union_spec,← l p,← r p]
  constructor
  · rintro ⟨X,xlr,px⟩
    rcases (V.laws.pair_spec _ _ _).mp xlr with rfl|rfl
    · exact .inl px
    · exact .inr px
  · rintro (pl|pr)
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),pl⟩
    · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),pr⟩

/-- Simultaneous letter substitution. The tag, rather than the
identity of the underlying object, determines which action is used. -/
theorem sharp_actual_em_recode_letters {K L : V.obj}
    (key : sharpTermTaggedWord V K N Z) (out : sharpTermTaggedWord V L N Z')
    (sub : V.sub Z H) (fm : V.Map F H Z') :
    ∃ D, V.Map D K L ∧
      (∀ j, V.mem j N → V.atPair D (V.ordered V.empty j) (V.ordered V.empty j)) ∧
      ∀ x, V.mem x Z → V.atPair D (V.ordered (V.succ V.empty) x)
        (V.ordered (V.succ V.empty) (V.app F x)) := by
  let z := V.empty
  let o := V.succ V.empty
  have ne : z ≠ o := (V.succ_ne V.empty).symm
  let P (a b : V.obj) :=
    (∃ j, V.mem j N ∧ a = V.ordered z j ∧ b = a) ∨
    ∃ x y, V.mem x Z ∧ a = V.ordered o x ∧ V.atPair F x y ∧ b = V.ordered o y
  obtain ⟨D,r⟩ := V.relate K L (push N (push Z (push F (push z (V.env o)))))
    (fun s => (∃ j, V.mem j (s 2) ∧ s 0 = V.ordered (s 5) j ∧ s 1 = s 0) ∨
      ∃ x y, V.mem x (s 3) ∧ s 0 = V.ordered (s 6) x ∧ V.atPair (s 4) x y ∧
        s 1 = V.ordered (s 6) y) (by int16410)
  change V.Rel K L D P at r
  have uniq (a b c : V.obj) (p : P a b) (q : P a c) : c = b := by
    rcases p with ⟨j,_,e,rfl⟩|⟨x,y,_,e,xy,rfl⟩ <;>
      rcases q with ⟨k,_,h,rfl⟩|⟨u,v,_,h,uv,rfl⟩
    · rfl
    · exact (ne (ordered_inj (M := V) (e.symm.trans h)).1).elim
    · exact (ne (ordered_inj (M := V) (h.symm.trans e)).1).elim
    · have xu := (ordered_inj (M := V) (e.symm.trans h)).2
      subst u
      exact congrArg (V.ordered o) ((map_at fm uv).symm.trans (map_at fm xy))
  have raw (j : V.obj) (jn : V.mem j N) : P (V.ordered z j) (V.ordered z j) :=
    .inl ⟨j,jn,rfl,rfl⟩
  have lit (x : V.obj) (xz : V.mem x Z) : P (V.ordered o x) (V.ordered o (V.app F x)) :=
    .inr ⟨x,_,xz,rfl,(fm.2 _ (sub _ xz)).2,rfl⟩
  obtain ⟨dm,_⟩ := r.map (fun a ak => by
    rcases (key _).mp ak with ⟨j,jn,rfl⟩|⟨x,xz,rfl⟩
    · exact ⟨_,(out _).mpr (.inl ⟨j,jn,rfl⟩),raw _ jn,fun c _ => uniq _ _ c (raw _ jn)⟩
    · exact ⟨_,(out _).mpr (.inr ⟨_,(fm.2 _ (sub _ xz)).1,rfl⟩),lit _ xz,
        fun c _ => uniq _ _ c (lit _ xz)⟩)
  exact ⟨D,dm,fun j jn => (r.2 _ _ ((key _).mpr (.inl ⟨j,jn,rfl⟩))
    ((out _).mpr (.inl ⟨j,jn,rfl⟩))).mpr (raw _ jn),
    fun x xz => (r.2 _ _ ((key _).mpr (.inr ⟨x,xz,rfl⟩))
      ((out _).mpr (.inr ⟨_,(fm.2 _ (sub _ xz)).1,rfl⟩))).mpr (lit _ xz)⟩

/-- Lift one internal map of letters to one internal tape of words.
No external enumeration of either the tape or its slots is used. -/
theorem sharp_actual_em_lift_letters {K L D : V.obj}
    (words : V.Map Words N WordStock)
    (wm : ∀ i, V.mem i N → V.Map (V.app Words i) V.omega K)
    (dm : V.Map D K L) :
    ∃ T S, V.Map T N S ∧ (∀ u, V.mem u S ↔ V.Map u V.omega L) ∧
      ∀ i n x y, V.mem i N → V.atPair (V.app Words i) n x → V.atPair D x y →
        V.atPair (V.app T i) n y := by
  obtain ⟨S,stock⟩ := V.map_space V.omega L
  let p (i t : V.obj) := ∀ w n x y, V.atPair Words i w → V.atPair w n x →
    V.atPair D x y → V.atPair t n y
  obtain ⟨T,r⟩ := V.relate N S (push Words (V.env D))
    (fun s => ∀ w n x y, V.atPair (s 2) (s 0) w → V.atPair w n x →
      V.atPair (s 3) x y → V.atPair (s 1) n y) (by int16410)
  change V.Rel N S T p at r
  obtain ⟨tm,tr⟩ := r.map (fun i hi => by
    let w := V.app Words i
    have m := wm i hi
    obtain ⟨t,b⟩ := V.relate V.omega L (push w (V.env D))
      (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) x (s 1)) (by int16410)
    change V.Rel V.omega L t (fun n y => ∃ x, V.atPair w n x ∧ V.atPair D x y) at b
    obtain ⟨m',_⟩ := b.map (fun n nn => by
      obtain ⟨xk,nx⟩ := m.2 _ nn
      obtain ⟨yl,xy⟩ := dm.2 _ xk
      exact ⟨_,yl,⟨_,nx,xy⟩,fun y _ ⟨x',nx',xy'⟩ =>
        (map_at dm xy').symm.trans (congrArg (V.app D) (map_at m nx').symm)⟩)
    have read : p i t := by
      intro w' n x y iw wx xy
      have eq : w = w' := map_at words iw
      subst w'
      exact (b.2 _ _ (pair_domain m wx).1 (pair_domain dm xy).2).mpr ⟨x,wx,xy⟩
    refine ⟨t,(stock _).mpr m',read,?_⟩
    intro u us hu
    have um := (stock _).mp us
    apply V.map_ext um m'
    intro n nn
    obtain ⟨xk,nx⟩ := m.2 _ nn
    have xy := (dm.2 _ xk).2
    have iw := (words.2 _ hi).2
    exact (map_at um (hu _ _ _ _ iw nx xy)).trans (map_at m' (read _ _ _ _ iw nx xy)).symm)
  exact ⟨T,S,tm,stock,fun i n x y hi => tr _ hi _ n x y (words.2 _ hi).2⟩

/-- Every register keeps its original predecessor addresses. Only
the seed operands move along F, even when different seeds coalesce. -/
theorem sharp_actual_em_recode_words
    (on : V.Ordinal N) (words : V.Map Words N WordStock)
    (legal : ∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Z ∧
      V.Map (V.app Words i) V.omega K)
    (sub : V.sub Z H) (fm : V.Map F H Z') :
    ∃ Words' WordStock', V.Map Words' N WordStock' ∧
      (∀ i, V.mem i N → ∃ K, sharpTermTaggedWord V K i Z' ∧
        V.Map (V.app Words' i) V.omega K) ∧
      ∀ i n, V.mem i N → V.mem n V.omega →
        (∀ j, V.mem j i → V.atPair (V.app Words i) n (V.ordered V.empty j) →
          V.atPair (V.app Words' i) n (V.ordered V.empty j)) ∧
        (∀ x, V.mem x Z → V.atPair (V.app Words i) n (V.ordered (V.succ V.empty) x) →
          V.atPair (V.app Words' i) n (V.ordered (V.succ V.empty) (V.app F x))) := by
  obtain ⟨K,key⟩ := sharp_actual_em_register_alphabet V N Z
  obtain ⟨L,out⟩ := sharp_actual_em_register_alphabet V N Z'
  obtain ⟨D,dm,mov,lit⟩ := sharp_actual_em_recode_letters key out sub fm
  have wm (i : V.obj) (hi : V.mem i N) : V.Map (V.app Words i) V.omega K := by
    obtain ⟨M,small,m⟩ := legal i hi
    refine sharp_em_map_widen m ?_
    intro z zm
    apply (key _).mpr
    rcases (small _).mp zm with ⟨j,ji,e⟩|f
    · exact .inl ⟨j,on.1 _ hi _ ji,e⟩
    · exact .inr f
  obtain ⟨T,S,tm,stock,read⟩ := sharp_actual_em_lift_letters words wm dm
  refine ⟨T,S,tm,?_,fun i n hi _ =>
    ⟨fun j ji e => read i n _ _ hi e (mov j (on.1 _ hi _ ji)),
      fun x xz e => read i n _ _ hi e (lit x xz)⟩⟩
  intro i hi
  obtain ⟨M,small,m⟩ := legal i hi
  obtain ⟨M',small'⟩ := sharp_actual_em_register_alphabet V i Z'
  have m' := (stock _).mp (tm.2 _ hi).1
  refine ⟨M',small',m'.1,fun n nn => ⟨?_,(m'.2 _ nn).2⟩⟩
  obtain ⟨xk,nx⟩ := m.2 _ nn
  apply (small' _).mpr
  rcases (small _).mp xk with ⟨j,ji,e⟩|⟨x,xz,e⟩
  · exact .inl ⟨j,ji,map_at m' (read i n _ _ hi (e ▸ nx) (mov j (on.1 _ hi _ ji)))⟩
  · exact .inr ⟨_,(fm.2 _ (sub _ xz)).1,map_at m' (read i n _ _ hi (e ▸ nx) (lit x xz))⟩

end IU13B2.Dyadic.InternalTree.Loom
