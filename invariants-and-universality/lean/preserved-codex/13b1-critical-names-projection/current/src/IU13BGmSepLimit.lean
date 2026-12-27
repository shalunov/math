import IU13BGmSepCells

/-! Construct the limiting point by internal Separation and selection.
The linked family and every digit, including a nonstandard digit, are
objects of this one model. -/
namespace IU13B.ModelBT.Wadge.Sep
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {X P Y J Z A B C D R S T U V W F G K b t x y f i n m q : M.obj}

def holds (M : ZFCModel.{u}) (F : M.obj) (Q : M.obj → M.obj → M.obj → Prop) :=
  ∃ D, M.mem D F ∧ ∀ x y f, entry M D x y f → Q x y f

def convergence (M : ZFCModel.{u}) (F x y f : M.obj) :=
  ∀ n, M.mem n M.omega → holds M F (fun a d u =>
    same M n x a ∧ same M n y d ∧ extendsAt M n f u)

theorem meet_point (p : Space M P Y X) (l : Linked M X F)
    (d : M.mem D F) (e : M.mem U F) :
    ∃ x y f, entry M D x y f ∧ entry M U x y f := by
  obtain ⟨z,h,g⟩ := l.2.2 _ _ d e
  obtain ⟨x,y,f,_,_,_,t⟩ := p.exists_entry (l.2.1 _ d _ h)
  exact ⟨x,y,f,entry_iff.mpr ⟨z,t,h⟩,entry_iff.mpr ⟨z,t,g⟩⟩

theorem eventual_iff (p : Space M P Y X) (l : Linked M X F) (d : M.mem D F)
    {Q : M.obj → M.obj → M.obj → Prop}
    (uniform : ∀ a b c, entry M D a b c → (Q x y f ↔ Q a b c)) :
    holds M F Q ↔ Q x y f := by
  constructor
  · rintro ⟨E,e,q⟩
    obtain ⟨a,b,c,r,s⟩ := meet_point p l d e
    exact (uniform a b c r).mpr (q _ _ _ s)
  · exact fun k => ⟨D,d,fun _ _ _ e => (uniform _ _ _ e).mp k⟩

theorem limit_reals (M : ZFCModel.{u}) (F : M.obj) :
    ∃ x y, real M x ∧ real M y ∧ ∀ i, M.mem i M.omega →
      (M.mem i x ↔ holds M F (fun a _ _ => M.mem i a)) ∧
      (M.mem i y ↔ holds M F (fun _ a _ => M.mem i a)) := by
  obtain ⟨x,r⟩ := M.cut M.omega (M.env F) (fun s => holds M (s 1) (fun a _ _ => M.mem (s 0) a))
    (by unfold holds
        repeat first | apply entry_def | apply D.some | apply D.atom | apply D.every |
          apply D.imp | apply D.both)
  obtain ⟨y,q⟩ := M.cut M.omega (M.env F) (fun s => holds M (s 1) (fun _ a _ => M.mem (s 0) a))
    (by unfold holds
        repeat first | apply entry_def | apply D.some | apply D.atom | apply D.every |
          apply D.imp | apply D.both)
  exact ⟨x,y,(M.laws.power_spec _ _).mpr (fun _ h => ((r _).mp h).1),
    (M.laws.power_spec _ _).mpr (fun _ h => ((q _).mp h).1),fun i hi =>
    ⟨⟨fun h => ((r _).mp h).2,fun h => (r _).mpr ⟨hi,h⟩⟩,
      ⟨fun h => ((q _).mp h).2,fun h => (q _).mpr ⟨hi,h⟩⟩⟩⟩

theorem limit_sequence (p : Space M P Y X) (l : Linked M X F) (s : stabilizes M F) :
    ∃ f, M.Map f M.omega M.omega ∧ ∀ i, M.mem i M.omega →
      holds M F (fun _ _ u => M.atPair u i (M.app f i)) := by
  obtain ⟨R,r⟩ := M.relate M.omega M.omega (M.env F)
    (fun s => holds M (s 2) (fun _ _ u => M.atPair u (s 0) (s 1)))
    (by unfold holds
        repeat first | apply entry_def | apply D.some | apply D.atom | apply D.every |
          apply D.imp | apply D.both | apply D.atPair)
  change M.Rel M.omega M.omega R (fun i j => holds M F (fun _ _ u => M.atPair u i j)) at r
  apply select r
  intro i hi
  obtain ⟨D,d,c⟩ := s _ (M.laws.infinity.1.2 _ hi)
  obtain ⟨x,y,f,h,_⟩ := meet_point p l d d
  have hf := (p.members (l.2.1 _ d _ h)).2.2
  refine ⟨_,(hf.2 _ hi).1,D,d,?_⟩
  intro a b u e
  have hu := (p.members (l.2.1 _ d _ e)).2.2
  rw [(c _ _ _ _ _ _ h e).2.2 i ((M.mem_succ _ _).mpr (.inr rfl))]
  exact (hu.2 _ hi).2

theorem point (p : Space M P Y X) (l : Linked M X F) (s : stabilizes M F) :
    ∃ x y f, real M x ∧ real M y ∧ M.mem f Y ∧ convergence M F x y f := by
  obtain ⟨x,y,hx,hy,r⟩ := limit_reals M F
  obtain ⟨f,hf,q⟩ := limit_sequence p l s
  refine ⟨x,y,f,hx,hy,(p.seq _).mpr hf,?_⟩
  intro n hn
  obtain ⟨D,d,c⟩ := s n hn
  refine ⟨D,d,?_⟩
  intro a b u h
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact (r i (M.omega_ord.1 _ hn _ hi)).1.trans
      (eventual_iff p l d (x := a) (y := b) (f := u) (fun _ _ _ k => (c _ _ _ _ _ _ h k).1 i hi))
  · intro i hi
    exact (r i (M.omega_ord.1 _ hn _ hi)).2.trans
      (eventual_iff p l d (x := a) (y := b) (f := u) (fun _ _ _ k => (c _ _ _ _ _ _ h k).2.1 i hi))
  · intro i hi
    obtain ⟨E,e,k⟩ := q _ (M.omega_ord.1 _ hn _ hi)
    obtain ⟨a',b',u',v,j⟩ := meet_point p l d e
    have hu := (p.members (l.2.1 _ d _ v)).2.2
    exact (map_at hu (k _ _ _ j)).symm.trans ((c _ _ _ _ _ _ v h).2.2 i hi)

end IU13B.ModelBT.Wadge.Sep
