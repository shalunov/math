import IU13B1ColumnFinal

/-! Generate both coordinates of every earlier square by genuine internal
enumerations, then decorate each pair with the prescribed section code and
membership bit. Internal sets of indices include any nonstandard elements. -/
namespace IU16410.ZFCModel.Columns13B1
open IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M F : ZFCModel.{u}}

theorem square_indices (M : ZFCModel.{u}) :
    ∃ f g, M.Map f M.omegaOne M.omegaOne ∧ M.Map g M.omegaOne M.omegaOne ∧
      ∀ i k, M.mem i M.omegaOne → M.mem k M.omegaOne →
        ∃ l, M.mem l M.omegaOne ∧ M.app f l = i ∧ M.app g l = k := by
  obtain ⟨I,hI⟩ := M.cartesian M.omegaOne M.omegaOne
  have z := M.laws.omegaOne_spec.2.1
  obtain ⟨w,hw,onto⟩ := onto_of_small (square (one_inf M) hI)
    ⟨_,(hI _).mpr ⟨_,_,z,z,rfl⟩⟩
  obtain ⟨r,hr⟩ := M.relate M.omegaOne M.omegaOne (M.env w)
    (fun s => ∃ t y, M.atPair (s 2) (s 0) t ∧ t = M.ordered (s 1) y) (by int16410)
  obtain ⟨s,hs⟩ := M.relate M.omegaOne M.omegaOne (M.env w)
    (fun s => ∃ t x, M.atPair (s 2) (s 0) t ∧ t = M.ordered x (s 1)) (by int16410)
  change M.Rel _ _ r (fun l x => ∃ t y, M.atPair w l t ∧ t = M.ordered x y) at hr
  change M.Rel _ _ s (fun l y => ∃ t x, M.atPair w l t ∧ t = M.ordered x y) at hs
  obtain ⟨f,hf,u⟩ := select hr (fun l hl => by
    obtain ⟨i,k,hi,_,t⟩ := (hI _).mp (hw.2 _ hl).1
    exact ⟨_,hi,_,k,(hw.2 _ hl).2,t⟩)
  obtain ⟨g,hg,v⟩ := select hs (fun l hl => by
    obtain ⟨i,k,_,hk,t⟩ := (hI _).mp (hw.2 _ hl).1
    exact ⟨_,hk,_,i,(hw.2 _ hl).2,t⟩)
  refine ⟨f,g,hf,hg,?_⟩
  intro i k hi hk
  obtain ⟨l,hl,t⟩ := onto _ ((hI _).mpr ⟨i,k,hi,hk,rfl⟩)
  obtain ⟨_,_,p,q⟩ := u _ hl
  obtain ⟨_,_,p',q'⟩ := v _ hl
  exact ⟨l,hl,(ordered_inj (M := M) (q.symm.trans ((map_at hw p).symm.trans t))).1,
    (ordered_inj (M := M) (q'.symm.trans ((map_at hw p').symm.trans t))).2⟩

def paint (F : ZFCModel.{u}) (X Y R b i t : F.obj) :=
  ∃ x y d, entry F X b i x ∧ entry F Y b i y ∧ d = F.ordered x y ∧ F.atPair R d t

theorem paint_def (F : ZFCModel.{u}) (X Y R b i t : Nat) :
    F.D (fun s => paint F (s X) (s Y) (s R) (s b) (s i) (s t)) := by
  unfold paint entry
  int16410

variable {a J X Y R : F.obj}

theorem decorate (hX : output F a J F.omega X) (hY : output F a J F.omega Y)
    (total : ∀ x y, F.mem x (F.power F.omega) → F.mem y (F.power F.omega) →
      ∃ t, F.mem t (F.power F.omega) ∧ F.atPair R (F.ordered x y) t) :
    ∃ U, output F a J F.omega U ∧
      ∀ b i, F.mem b a → F.mem i J →
        F.atPair R (F.ordered (row F X b i) (row F Y b i)) (row F U b i) := by
  obtain ⟨S,s⟩ := F.map_space J (F.power F.omega)
  obtain ⟨D,d⟩ := F.relate a S (push X (push Y (F.env R)))
    (fun u => ∀ i t, F.atPair (u 1) i t → paint F (u 2) (u 3) (u 4) (u 0) i t)
    (by
      apply D.every
      apply D.every
      apply D.imp
      · apply D.atPair
      apply paint_def)
  change F.Rel _ _ D (fun b r => ∀ i t, F.atPair r i t → paint F X Y R b i t) at d
  obtain ⟨U,m,k⟩ := select d (fun b hb => by
    obtain ⟨V,v⟩ := F.relate J (F.power F.omega) (push X (push Y (push R (F.env b))))
      (fun u => paint F (u 2) (u 3) (u 4) (u 5) (u 0) (u 1)) (by apply paint_def)
    change F.Rel _ _ V (paint F X Y R b) at v
    obtain ⟨W,w,l⟩ := select v (fun i hi => by
      obtain ⟨t,ht,p⟩ := total _ _ (row_real hX hb hi) (row_real hY hb hi)
      exact ⟨t,ht,_,_,_,(entry_iff hX).mpr ⟨hb,hi,rfl⟩,
        (entry_iff hY).mpr ⟨hb,hi,rfl⟩,rfl,p⟩)
    refine ⟨W,(s _).mpr w,?_⟩
    intro i t ht
    rw [← map_at w ht]
    exact l _ (pair_domain w ht).1)
  refine ⟨U,⟨S,s,m⟩,?_⟩
  intro b i hb hi
  have r := (s _).mp (m.2 b hb).1
  obtain ⟨x,y,_,p,q,rfl,t⟩ := k b hb _ _ (r.2 i hi).2
  obtain ⟨_,_,rfl⟩ := (entry_iff hX).mp p
  obtain ⟨_,_,rfl⟩ := (entry_iff hY).mp q
  exact t

theorem make_codes {C : F.obj} (hX : output F a J F.omega X)
    (hY : output F a J F.omega Y) (c : F.Map C (F.power F.omega) (F.power F.omega)) :
    ∃ K, output F a J F.omega K ∧
      ∀ b i, F.mem b a → F.mem i J → F.atPair C (row F X b i) (row F K b i) := by
  obtain ⟨I,hI⟩ := F.cartesian (F.power F.omega) (F.power F.omega)
  obtain ⟨R,r⟩ := F.relate I (F.power F.omega) (F.env C)
    (fun s => ∃ x y, s 0 = F.ordered x y ∧ F.atPair (s 2) x (s 1)) (by int16410)
  obtain ⟨K,hK,v⟩ := decorate (R := R) hX hY (fun x y hx hy =>
    ⟨_,(c.2 _ hx).1,(r.2 _ _ ((hI _).mpr ⟨x,y,hx,hy,rfl⟩) (c.2 _ hx).1).mpr
      ⟨x,y,rfl,(c.2 _ hx).2⟩⟩)
  refine ⟨K,hK,?_⟩
  intro b i hb hi
  have t := (hI _).mpr ⟨_,_,row_real hX hb hi,row_real hY hb hi,rfl⟩
  obtain ⟨x,y,p,q⟩ := (r.2 _ _ t (row_real hK hb hi)).mp (v _ _ hb hi)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := F) p
  exact q

theorem make_truth (A : F.obj) (hX : output F a J F.omega X) (hY : output F a J F.omega Y) :
    ∃ U, output F a J F.omega U ∧
      ∀ b i, F.mem b a → F.mem i J →
        (F.mem F.empty (row F U b i) ↔ F.atPair A (row F X b i) (row F Y b i)) := by
  obtain ⟨I,hI⟩ := F.cartesian (F.power F.omega) (F.power F.omega)
  obtain ⟨R,r⟩ := F.relate I (F.power F.omega) (push F.empty (F.env A))
    (fun s => F.mem (s 2) (s 1) ↔ F.mem (s 0) (s 3)) (by int16410)
  change F.Rel _ _ R (fun d t => F.mem F.empty t ↔ F.mem d A) at r
  obtain ⟨U,hU,v⟩ := decorate (R := R) hX hY (fun x y hx hy => by
    have t := (hI _).mpr ⟨x,y,hx,hy,rfl⟩
    by_cases h : F.mem (F.ordered x y) A
    · have w := (F.laws.power_spec F.omega F.omega).mpr (fun _ z => z)
      exact ⟨_,w,(r.2 _ _ t w).mpr ⟨fun _ => h,fun _ => F.laws.infinity.1.1⟩⟩
    · have w := (F.laws.power_spec F.omega F.empty).mpr
        (fun z t => (F.laws.empty_spec z t).elim)
      exact ⟨_,w,(r.2 _ _ t w).mpr
        ⟨fun p => (F.laws.empty_spec _ p).elim,fun p => (h p).elim⟩⟩)
  refine ⟨U,hU,?_⟩
  intro b i hb hi
  have t := (hI _).mpr ⟨_,_,row_real hX hb hi,row_real hY hb hi,rfl⟩
  exact (r.2 _ _ t (row_real hU hb hi)).mp (v _ _ hb hi)

end IU16410.ZFCModel.Columns13B1
