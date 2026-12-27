import IU13BLzBounds

/-! The recursion range consists of triples (index, left piece, right piece).
Each pair of pieces must still be inseparable by any internal Borel event. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X b K J u z y A B i q r : M.obj}

theorem enumerate_book (h : Book M M.omega X K) :
    ∃ E e, Book M M.omega X E ∧ M.sub K E ∧ M.Map e M.omega E ∧ M.Onto e M.omega E := by
  have eq (U) (m : M.mem U (M.singleton X)) : U = X := ((M.laws.pair_spec _ _ _).mp m).elim id id
  have c : Cover M M.omega X (M.singleton X) := ⟨small_one eq,fun U m => by
    rw [eq _ m]; exact fun _ a => a,fun _ a => ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),a⟩⟩
  obtain ⟨E,m,w⟩ := small_add h.1 (M.singleton X)
  obtain ⟨e,f,g⟩ := onto_of_small m ⟨_,(w _).mpr (.inr rfl)⟩
  exact ⟨E,e,⟨m,fun D p => ((w _).mp p).elim (h.2 _) (fun a => a.symm ▸ c)⟩,
    fun _ a => (w _).mpr (.inl a),f,g⟩

def Row (M : ZFCModel.{u}) (z i A B : M.obj) : Prop :=
  ∃ w, z = M.ordered i w ∧ w = M.ordered A B

def State (M : ZFCModel.{u}) (o X b z : M.obj) : Prop :=
  ∃ i A B, Row M z i A B ∧ M.mem i o ∧ M.sub A X ∧ M.sub B X ∧ ¬Apart M b A B

theorem def_row (M : ZFCModel.{u}) (z i A B : Nat) :
    M.D (fun a => Row M (a z) (a i) (a A) (a B)) := by unfold Row; int16410

theorem rows_unique {x j C D : M.obj} (h : Row M x i A B) (k : Row M x j C D) :
    i = j ∧ A = C ∧ B = D := by
  obtain ⟨_,rfl,rfl⟩ := h
  obtain ⟨_,e,rfl⟩ := k
  have w := ordered_inj (M := M) e
  exact ⟨w.1,ordered_inj (M := M) w.2⟩

theorem states (X b : M.obj) :
    ∃ J, ∀ z, M.mem z J ↔ State M M.omega X b z := by
  obtain ⟨P,p⟩ := M.cartesian (M.power X) (M.power X)
  obtain ⟨Q,q⟩ := M.cartesian M.omega P
  obtain ⟨J,k⟩ := M.cut Q (push M.omega (push X (M.env b)))
    (fun a => State M (a 1) (a 2) (a 3) (a 0)) (by
      unfold State
      repeat first | apply def_row | apply def_apart | apply D.some | apply D.both | apply D.neg | apply D.atom |
        apply D.sub | apply def_row | apply def_apart)
  refine ⟨J,fun z => ⟨fun m => ((k _).mp m).2,fun m => (k _).mpr ⟨?_,m⟩⟩⟩
  obtain ⟨n,A,B,⟨w,e,rfl⟩,hn,a,d,_⟩ := m
  exact (q _).mpr ⟨_,_,hn,(p _).mpr ⟨_,_,(M.laws.power_spec _ _).mpr a,
    (M.laws.power_spec _ _).mpr d,rfl⟩,e⟩

def NextRow (M : ZFCModel.{u}) (e z y : M.obj) : Prop :=
  ∃ i A B j C D c, Row M z i A B ∧ Row M y j C D ∧ j = M.succ i ∧
    M.atPair e i c ∧ M.sub C A ∧ M.sub D B ∧
      (∃ V, M.mem V c ∧ M.sub C V) ∧ ∃ W, M.mem W c ∧ M.sub D W

theorem successor {e : M.obj} (s : SigmaOn M X b) (h : Book M M.omega X K)
    (he : M.Map e M.omega K) (j : ∀ z, M.mem z J ↔ State M M.omega X b z) :
    ∃ f, M.Map f J J ∧ ∀ z, M.mem z J → NextRow M e z (M.app f z) := by
  obtain ⟨S,H⟩ := M.relate J J (M.env e)
    (fun a => NextRow M (a 2) (a 0) (a 1)) (by
      unfold NextRow
      repeat first | apply def_row | apply def_apart | apply D.some | apply D.both | apply D.atom | apply D.sub |
        apply D.atPair | apply def_row | apply D.succEq)
  refine select H ?_
  intro z m
  obtain ⟨i,A,B,w,n,a,d,k⟩ := (j z).mp m
  obtain ⟨U,V,t,l,p,g,r'⟩ := refine_pair s a d k (h.2 _ (he.2 _ n).1)
  exact ⟨M.ordered (M.succ i) (M.ordered U V),
    (j _).mpr ⟨_,_,_,⟨_,rfl,rfl⟩,M.laws.infinity.1.2 _ n,
      fun _ v => a _ (t _ v),fun _ v => d _ (l _ v),r'⟩,
    i,A,B,_,U,V,_,w,⟨_,rfl,rfl⟩,rfl,(he.2 _ n).2,t,l,p,g⟩

end IU13B.ModelBT.Line.Lz
