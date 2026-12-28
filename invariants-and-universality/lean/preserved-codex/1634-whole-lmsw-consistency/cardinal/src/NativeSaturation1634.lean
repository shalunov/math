import NativeBoxes1634

/-! In the ground, form one maximal family of decisions for all arguments
of a countable map. Its closed coordinates form a chain. For each fixed
argument the other coordinates form an antichain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {P Q R : Poset V} {p q r s A B U S a o : V.obj}

def Listed (w : Boxed P Q R) (o a A B p q t : V.obj) :=
  Refines P (hard V t) p ∧ Refines Q (soft V t) q ∧ V.mem (arg V t) A ∧ V.mem (res V t) B ∧
    mark R o a (w.pack (hard V t) (soft V t)) (arg V t) (res V t)

theorem listedDP (c : Coded V P) (d : Coded V Q) (e : Coded V R)
    (w : Boxed P Q R) (o a A B p q : V.obj) :
    DP (singleC V) (Listed w o a A B p q) := by
  apply DP.both (refinesDP c (hardDF V (DF.input _)) (DF.const _ p))
  apply DP.both (refinesDP d (softDF V (DF.input _)) (DF.const _ q))
  apply DP.both (DP.mem (argDF V (DF.input _)) (DF.const _ A))
  apply DP.both (DP.mem (resDF V (DF.input _)) (DF.const _ B))
  exact markDP e _ _ (w.internal (hardDF V (DF.input _)) (softDF V (DF.input _)))
    (argDF V (DF.input _)) (resDF V (DF.input _))

theorem saturate (c : Coded V P) (d : Coded V Q) (e : Coded V R)
    (w : Boxed P Q R) (o a A B p q : V.obj) :
    ∃ S, (∀ t, V.mem t S → Listed w o a A B p q t) ∧
      (∀ t u, V.mem t S → V.mem u S → t ≠ u → apart P Q t u) ∧
      ∀ i j x y, Refines P i p → Refines Q j q → V.mem x A → V.mem y B →
        mark R o a (w.pack i j) x y →
        (∀ u, V.mem u S → apart P Q (datum V i j x y) u) → V.mem (datum V i j x y) S := by
  obtain ⟨X,_,hx,_⟩ := c
  obtain ⟨Y,_,hy,_⟩ := d
  obtain ⟨T,t⟩ := V.cartesian X Y
  obtain ⟨Z,z⟩ := V.cartesian A B
  obtain ⟨W,f⟩ := V.cartesian T Z
  obtain ⟨U,k⟩ := V.defineSet W _ (listedDP ⟨_,_,hx,by assumption⟩ ⟨_,_,hy,by assumption⟩ e w o a A B p q)
  obtain ⟨S,g,l,m⟩ := maximal U (apartDP (P:=P) (Q:=Q) ⟨_,_,hx,by assumption⟩ ⟨_,_,hy,by assumption⟩)
    (fun _ _ _ _ h => ⟨h.1.symm,fun u b => h.2 u.symm b.symm⟩)
  refine ⟨S,fun _ h => ((k _).mp (g _ h)).2,l,?_⟩
  intro i j x y hp hq ax by' v
  apply m
  apply (k _).mpr
  refine ⟨(f _).mpr ⟨_,_,(t _).mpr ⟨i,j,(hx _).mpr hp.1,(hy _).mpr hq.1,rfl⟩,
    (z _).mpr ⟨x,y,ax,by',rfl⟩,rfl⟩,?_⟩
  simp only [Listed,hard,soft,arg,res,datum,π₀_pair,π₁_pair]
  exact ⟨hp,hq,ax,by',v⟩

theorem family_size (d : Coded V Q) (cc : Chain Q V.omega) (w : Boxed P Q R)
    (sz : V.AtMost A V.omega) (s : ∀ t, V.mem t S → Listed w o a A B p q t)
    (l : ∀ t u, V.mem t S → V.mem u S → t ≠ u → apart P Q t u) :
    V.AtMost S V.omega := by
  obtain ⟨r,k⟩ := V.defineRel A S (fun x t => x = arg V t)
    (DP.eq (DF.here _).up (argDF V (DF.here _)))
  apply cover_bound (r:=r) ⟨V.omega_card,.inl rfl⟩ sz
  · intro t ht
    have u := (s _ ht).2.2.1
    exact ⟨_,u,(k.2 _ _ u ht).mpr rfl⟩
  intro x hx C m
  have sub : V.sub C S := fun _ h => ((m _).mp h).1
  have xy (t) (ht : V.mem t C) : x = arg V t := (k.2 _ _ hx (sub _ ht)).mp ((m _).mp ht).2
  have ok (t) (ht : V.mem t C) := (s _ (sub _ ht)).2.1.1
  have uniq (t u) (ht : V.mem t C) (hu : V.mem u C) (b : Compatible Q (soft V t) (soft V u)) :
      t = u := by
    by_contra ne
    exact (l t u (sub _ ht) (sub _ hu) ne).2 ((xy _ ht).symm.trans (xy _ hu)) b
  obtain ⟨Y,_,ky,_⟩ := d
  obtain ⟨D,i,_⟩ := image_sub (softDF V) C Y (fun _ h => (ky _).mpr (ok _ h))
  have anti : Anti Q D := by
    constructor
    · intro y hy
      obtain ⟨_,hv,rfl⟩ := (i y).mp hy
      exact ok _ hv
    · intro t u ht hu b
      obtain ⟨a,ha,rfl⟩ := (i t).mp ht
      obtain ⟨b',hb,rfl⟩ := (i u).mp hu
      exact congrArg _ (uniq _ _ ha hb b)
  apply IU16410.ZFCModel.trans _ (cc _ anti)
  obtain ⟨F,f⟩ := V.defineRel C D (fun t y => soft V t = y)
    (DP.eq (softDF V (DF.here _).up) (DF.here _))
  apply disjoint_codes f
  · exact fun _ h => ⟨_,(i _).mpr ⟨_,h,rfl⟩,rfl⟩
  rintro t u _ ht hu _ rfl e
  exact uniq _ _ ht hu ⟨_,self (ok _ ht),e ▸ self (ok _ hu)⟩

theorem close_family (c : Coded V P) (d : Coded V Q) (cl : Closed P)
    (cc : Chain Q V.omega) (w : Boxed P Q R) (hp : P.valid p)
    (sz : V.AtMost A V.omega) (s : ∀ t, V.mem t S → Listed w o a A B p q t)
    (l : ∀ t u, V.mem t S → V.mem u S → t ≠ u → apart P Q t u) :
    ∃ r, Refines P r p ∧ ∀ t, V.mem t S → Refines P r (hard V t) := by
  have size := family_size d cc w sz s l
  obtain ⟨X,_,f,_⟩ := c
  obtain ⟨D,m,u⟩ := image_sub (hardDF V) S X (fun _ h => (f _).mpr (s _ h).1.1)
  have dom (x) (hx : V.mem x D) : Refines P x p := by
    obtain ⟨_,ht,rfl⟩ := (m x).mp hx
    exact (s _ ht).1
  have desc : Descending P D := by
    intro i j hi hj
    obtain ⟨t,ht,rfl⟩ := (m i).mp hi
    obtain ⟨v,hv,rfl⟩ := (m j).mp hj
    by_cases eq : t = v
    · subst v
      exact .inl (self (s _ ht).1.1)
    exact (l _ _ ht hv eq).1
  obtain ⟨r,z,b⟩ := cl _ hp _ (IU16410.ZFCModel.trans u size) dom desc
  exact ⟨r,z,fun _ h => b _ ((m _).mpr ⟨_,h,rfl⟩)⟩
end
end IU1634.Native
