import IU13B2InternalTransfinite

/-! Four simultaneous families must use one old ordinal and one restricted
filter. Interleave their names inside the original ground before thinning. -/
namespace IU16410.ZFCModel.Columns13B1
open IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}}
variable {I f g P L X Y A B : M.obj}

/-- Select the index for tag d using an internal pairing injection. -/
theorem tag_map {w d : M.obj} (hp : M.Product M.omegaOne M.omega I)
    (hw : M.Map w I M.omegaOne) (hd : M.mem d M.omega) :
    ∃ f, M.Map f M.omegaOne M.omegaOne ∧
      ∀ i, M.mem i M.omegaOne → M.app f i = M.app w (M.ordered i d) := by
  obtain ⟨R,r⟩ := M.relate M.omegaOne M.omegaOne (push w (M.env d))
    (fun s => ∃ t, t = M.ordered (s 0) (s 3) ∧ M.atPair (s 2) t (s 1)) (by int16410)
  obtain ⟨f,hf,t⟩ := select r (fun i h => by
    have m := (hp _).mpr ⟨i,d,h,hd,rfl⟩
    exact ⟨_,(hw.2 _ m).1,_,rfl,(hw.2 _ m).2⟩)
  refine ⟨f,hf,?_⟩
  intro i h
  obtain ⟨z,p,q⟩ := t i h
  change z = M.ordered i d at p
  subst z
  exact (map_at hw q).symm

/-- The two injections live in the same model as the names. -/
theorem split_indices (M : ZFCModel.{u}) :
    ∃ f g, M.Map f M.omegaOne M.omegaOne ∧ M.Map g M.omegaOne M.omegaOne ∧
      M.InjOn f M.omegaOne ∧ M.InjOn g M.omegaOne ∧
      ∀ i k, M.mem i M.omegaOne → M.mem k M.omegaOne → M.app f i ≠ M.app g k := by
  obtain ⟨I,hI⟩ := M.cartesian M.omegaOne M.omega
  obtain ⟨w,hw,inj⟩ := slot_bound hI
  have z := M.laws.infinity.1.1
  have o := M.laws.infinity.1.2 _ z
  obtain ⟨f,hf,t⟩ := tag_map hI hw z
  obtain ⟨g,hg,u⟩ := tag_map hI hw o
  refine ⟨f,g,hf,hg,?_,?_,?_⟩
  · intro i k hi hk e
    rw [t _ hi,t _ hk] at e
    exact (ordered_inj (M := M) (inj _ _ ((hI _).mpr ⟨i,_,hi,z,rfl⟩)
      ((hI _).mpr ⟨k,_,hk,z,rfl⟩) e)).1
  · intro i k hi hk e
    rw [u _ hi,u _ hk] at e
    exact (ordered_inj (M := M) (inj _ _ ((hI _).mpr ⟨i,_,hi,o,rfl⟩)
      ((hI _).mpr ⟨k,_,hk,o,rfl⟩) e)).1
  · intro i k hi hk e
    rw [t _ hi,u _ hk] at e
    exact M.succ_ne _ (ordered_inj (M := M) (inj _ _ ((hI _).mpr ⟨i,_,hi,z,rfl⟩)
      ((hI _).mpr ⟨k,_,hk,o,rfl⟩) e)).2.symm

def part (M : ZFCModel.{u}) (N f b t : M.obj) :=
  ∃ u p j n i v w, t = M.ordered u p ∧ u = M.ordered j n ∧ M.atPair f i j ∧
    M.atPair N b v ∧ w = M.ordered i n ∧ M.atPair v w p

theorem part_def (M : ZFCModel.{u}) (N f b t : Nat) :
    M.D (fun s => part M (s N) (s f) (s b) (s t)) := by
  unfold part
  int16410

theorem part_iff {i b n p j : M.obj} (m : M.Map X M.omegaTwo A)
    (hf : M.Map f M.omegaOne M.omegaOne) (hb : M.mem b M.omegaTwo)
    (e : j = M.ordered i n) :
    part M X f b (M.ordered j p) ↔
      ∃ k, M.mem k M.omegaOne ∧ M.app f k = i ∧
        M.atPair (M.app X b) (M.ordered k n) p := by
  subst j
  constructor
  · rintro ⟨u,r,a,c,k,v,w,s,t,l,d,q,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) s
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
    subst w
    rw [← map_at m d] at h
    exact ⟨k,(pair_domain hf l).1,map_at hf l,h⟩
  · rintro ⟨k,hk,rfl,h⟩
    exact ⟨_,_,_,_,_,_,_,rfl,rfl,(hf.2 _ hk).2,(m.2 _ hb).2,rfl,h⟩

theorem part_hit {i b n p : M.obj} (m : M.Map X M.omegaTwo A)
    (hf : M.Map f M.omegaOne M.omegaOne) (inj : M.InjOn f M.omegaOne)
    (hb : M.mem b M.omegaTwo) (hi : M.mem i M.omegaOne) :
    part M X f b (M.ordered (M.ordered (M.app f i) n) p) ↔
      M.atPair (M.app X b) (M.ordered i n) p := by
  rw [part_iff m hf hb rfl]
  constructor
  · rintro ⟨k,hk,e,q⟩
    exact inj _ _ hk hi e ▸ q
  · exact fun h => ⟨_,hi,rfl,h⟩

def readsAt (M : ZFCModel.{u}) (P L R X f : M.obj) :=
  ∀ (G : M.obj → Prop), Meets M P L G →
    ∀ b i n, M.mem b M.omegaTwo → M.mem i M.omegaOne → M.mem n M.omega →
      (read M G (M.app R b) (M.ordered (M.app f i) n) ↔
        read M G (M.app X b) (M.ordered i n))

theorem read_part {R V : M.obj}
    (m : M.Map X M.omegaTwo A) (k : M.Map Y M.omegaTwo B)
    (hf : M.Map f M.omegaOne M.omegaOne) (hg : M.Map g M.omegaOne M.omegaOne)
    (inj : M.InjOn f M.omegaOne)
    (dis : ∀ i l, M.mem i M.omegaOne → M.mem l M.omegaOne → M.app f i ≠ M.app g l)
    (hI : M.Product M.omegaOne M.omega I) (hV : M.Product I P V)
    (r : ∀ b, M.mem b M.omegaTwo → ∀ t, M.mem t V →
      (M.mem t (M.app R b) ↔ part M X f b t ∨ part M Y g b t)) :
    readsAt M P L R X f := by
  intro G h b i n hb hi hn
  have eq (p) (hp : G p) :
      M.atPair (M.app R b) (M.ordered (M.app f i) n) p ↔
        M.atPair (M.app X b) (M.ordered i n) p := by
    have mem := (hV _).mpr ⟨_,p,(hI _).mpr ⟨_,n,(hf.2 _ hi).1,hn,rfl⟩,h.inside _ hp,rfl⟩
    apply (r b hb _ mem).trans
    rw [part_hit m hf inj hb hi,part_iff k hg hb rfl]
    exact ⟨fun z => z.resolve_right (fun ⟨l,hl,e,_⟩ => dis i l hi hl e.symm),Or.inl⟩
  exact ⟨fun ⟨p,hp,t⟩ => ⟨p,hp,(eq p hp).mp t⟩,
    fun ⟨p,hp,t⟩ => ⟨p,hp,(eq p hp).mpr t⟩⟩

theorem pack_names (P L : M.obj)
    (m : M.Map X M.omegaTwo A) (k : M.Map Y M.omegaTwo B)
    (hf : M.Map f M.omegaOne M.omegaOne) (hg : M.Map g M.omegaOne M.omegaOne)
    (fi : M.InjOn f M.omegaOne) (gi : M.InjOn g M.omegaOne)
    (dis : ∀ i l, M.mem i M.omegaOne → M.mem l M.omegaOne → M.app f i ≠ M.app g l) :
    ∃ R D, M.Map R M.omegaTwo D ∧ readsAt M P L R X f ∧ readsAt M P L R Y g := by
  obtain ⟨I,hI⟩ := M.cartesian M.omegaOne M.omega
  obtain ⟨V,hV⟩ := M.cartesian I P
  obtain ⟨T,hT⟩ := M.relate M.omegaTwo V (push X (push f (push Y (M.env g))))
    (fun s => part M (s 2) (s 3) (s 0) (s 1) ∨ part M (s 4) (s 5) (s 0) (s 1))
    (by apply D.either <;> apply part_def)
  change M.Rel _ _ T (fun b t => part M X f b t ∨ part M Y g b t) at hT
  obtain ⟨R,r,w⟩ := M.sections M.omegaTwo V T
  have e (b) (hb : M.mem b M.omegaTwo) (t) (ht : M.mem t V) :=
    (w b hb t ht).trans (hT.2 b t hb ht)
  exact ⟨R,_,r,read_part m k hf hg fi dis hI hV e,
    read_part k m hg hf gi (fun i l hi hl => Ne.symm (dis l i hl hi))
      hI hV (fun b hb t ht => (e b hb t ht).trans or_comm)⟩

end IU16410.ZFCModel.Columns13B1
