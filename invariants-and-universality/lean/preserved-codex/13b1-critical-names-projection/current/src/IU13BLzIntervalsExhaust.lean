import IU13BLzIntervalsHeights

/-! Pull each subspace Borel restriction up to the Borel algebra of
the whole square. Choose the sequence by first-order Selection, then
take its internal countable union. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {N t b P A a I Q D i : M.obj}

def Restricted (M : ZFCModel.{u}) (X plus order zero N A i D : M.obj) : Prop :=
  ∃ c a z I Q, M.atPair N i c ∧ M.mem a X ∧ z = M.ordered c a ∧
    M.atPair plus z zero ∧ Segment M X order a c I ∧ M.Product I I Q ∧ Part M Q A D

theorem restriction_table (L : Line M) (N A S : M.obj) :
    ∃ R, M.Rel M.omega S R (Restricted M L.X L.plus L.order L.z N A) := by
  exact M.relate M.omega S
    (push L.X (push L.plus (push L.order (push L.z (push N (M.env A))))))
    (fun s => Restricted M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1)) (by
      unfold Restricted Segment Sets.Product Part
      int16410)

def LocalBorel (M : ZFCModel.{u}) (L : Line M) (t N A : M.obj) : Prop :=
  ∀ i, M.mem i M.omega → i ≠ M.empty → ∀ a I Q D r d, M.mem a L.X →
    L.add (M.app N i) a = L.z → Segment M L.X L.order a (M.app N i) I →
    M.Product I I Q → Part M Q A D → Subspace M I t r → Generated M I r d →
    BorelSquare M Q r D

theorem restricted_event (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (n : Naturals M L N) (hp : M.Product L.X L.X P) (h : LocalBorel M L t N A)
    (hi : M.mem i M.omega) :
    ∃ W, BorelSquare M P t W ∧ Restricted M L.X L.plus L.order L.z N A i W := by
  have m := (n.map.2 _ hi).1
  obtain ⟨u,y,e⟩ := l.neg _ m
  obtain ⟨J,j⟩ := segment L u (M.app N i)
  obtain ⟨R,q⟩ := M.cartesian J J
  obtain ⟨W,w⟩ := part (M := M) R A
  obtain ⟨T,r,add,_⟩ := l.tables
  have z : M.atPair L.plus (M.ordered (M.app N i) u) L.z := by
    have v := (add.2 _ ((r _).mpr ⟨_,_,m,y,rfl⟩)).2
    change M.atPair L.plus _ (L.add (M.app N i) u) at v
    rw [e] at v
    exact v
  refine ⟨W,?_,_,_,_,_,_,(n.map.2 _ hi).2,y,rfl,z,j,q,w⟩
  by_cases ne : i = M.empty
  · have eq : M.app N i = L.z := ne ▸ n.zero
    have z' : u = L.z := by rw [eq,zero_add l y] at e; exact e
    have pt (x) (hx : M.mem x J) : x = L.z := by
      obtain ⟨_,m',n'⟩ := (j x).mp hx
      rw [z'] at m'
      rw [eq] at n'
      exact n'.elim id (fun lt => (not_back l lt m').elim)
    have uniq (x) (hx : M.mem x R) : x = M.ordered L.z L.z := by
      obtain ⟨v,v',a',b',rfl⟩ := (q x).mp hx
      rw [pt _ a',pt _ b']
    have closed := square_closed l top y m j hp q
    refine ⟨fun _ g => closed.1 _ ((w _).mp g).1,fun S σ op => ?_⟩
    by_cases non : ∃ x, M.mem x W
    · obtain ⟨x,hx⟩ := non
      have equal : W = R := M.laws.ext _ _ fun k =>
        ⟨fun p => ((w _).mp p).1,fun m' =>
          ((uniq _ ((w _).mp hx).1).trans (uniq _ m').symm) ▸ hx⟩
      exact equal.symm ▸ closed.2 S σ op
    · have empty : W = M.empty := M.laws.ext _ _ fun x =>
        ⟨fun a' => (non ⟨x,a'⟩).elim,fun a' => (M.laws.empty_spec _ a').elim⟩
      exact empty.symm ▸ σ.empty
  · obtain ⟨r',d,v,t'⟩ := subspace (M := M) J t
    exact lift_square l top y m (.inr (positive_half l n hi ne y e)) j v hp q
      (h i hi ne u J R W r' d y e j q w v t')

theorem of_restrictions (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (n : Naturals M L N) (hp : M.Product L.X L.X P) (a' : M.sub A P)
    (h : LocalBorel M L t N A) : BorelSquare M P t A := by
  obtain ⟨_,S,_,s,bp⟩ := square_events M P t
  obtain ⟨R,r⟩ := restriction_table L N A S
  obtain ⟨e,m,u⟩ := select r fun j hj => by
    obtain ⟨W,w,p⟩ := restricted_event l top n hp h hj
    exact ⟨W,(bp _).mpr w,p⟩
  obtain ⟨B,d,v⟩ := s.sigma.union e m
  have eq : B = A := by
    apply M.laws.ext
    intro z
    rw [v]
    constructor
    · rintro ⟨j,hj,g⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,w⟩ := u _ hj
      exact ((w _).mp g).2
    · intro za
      obtain ⟨x,y,hx,hy,rfl⟩ := (hp _).mp (a' _ za)
      obtain ⟨j,hj,_,key⟩ := cover_two l n hx hy
      obtain ⟨c',v',_,_,_,c'',g,rfl,q,k,p,w⟩ := u _ hj
      have tie := map_at n.map c''
      subst c'
      obtain ⟨_,_,add,_⟩ := l.tables
      obtain ⟨x₁,x₂,y₁,y₂⟩ := key v' g (map_at add q)
      exact ⟨j,hj,(w _).mpr ⟨(p _).mpr ⟨x,y,(k _).mpr ⟨hx,.inr x₁,.inr x₂⟩,
        (k _).mpr ⟨hy,.inr y₁,.inr y₂⟩,rfl⟩,za⟩⟩
  exact (bp _).mp (eq ▸ d)

theorem restriction_tests (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (B : Generated M L.X t b) (n : Naturals M L N)
    (sects : Sections M L.X b A) (tests : Tests M L.X t b A)
    (hi : M.mem i M.omega) (ha : M.mem a L.X) (eq : L.add (M.app N i) a = L.z)
    (s : Segment M L.X L.order a (M.app N i) I) (q : M.Product I I Q) (w : Part M Q A D)
    {r d : M.obj} (u : Subspace M I t r) (C : Generated M I r d) :
    M.sub D Q ∧ Sections M I d D ∧ Tests M I r d D :=
  square_restrict l top B ha (n.map.2 _ hi).1
    (symmetric l ha (n.map.2 _ hi).1 eq (nonnegative l n hi)) s u C q w sects tests

end IU13B.ModelBT.Line.Intervals
