import IU4102ParentFanout
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def EntryFits (w i S : V) : Prop :=
  (void i → RealRoster w S) ∧
  ((∃ j, succ j i) → graph S (el w) (fun U => sub U w)) ∧
  (lim i → graph S (el w) (fun p => maps p w w))

def FirstEntry (w a L W i x S : V) : Prop :=
  ((void i ∨ lim i) ∧ S = x) ∨
    ((∃ j, succ j i) ∧ ∃ U, BitMasks w x U ∧ PhysicalMaskAt w a L W i U S)

def firstEntryF (w a L W i x S : Nat) : F :=
  alt (both (alt (voidF i) (limF i)) (.eq S x)) (both (ex (succF 0 (i+1)))
    (ex (both (bitMasksF (w+1) (x+1) 0)
      (physicalMaskAtF (w+1) (a+1) (L+1) (W+1) (i+1) 0 (S+1)))))

theorem firstEntryS (s : Nat → V) (w a L W i x S : Nat) :
    sat (firstEntryF w a L W i x S) s ↔
      FirstEntry (s w) (s a) (s L) (s W) (s i) (s x) (s S) := by
  simp only [firstEntryF,FirstEntry,orS,andS,voidS,limS,sat,exS,succS,bitMasksS,physicalMaskAtS,push]

theorem realRosterPaths (H : ZF V) {w x : V} (hw : omega w) (gx : RealRoster w x) :
    graph x (el w) (fun p => maps p w w) :=
  retype gx fun _ _ v => retype (typed gx v).2 fun _ _ h =>
    bitsInsideOmega H hw (typed (typed gx v).2 h).2

theorem firstEntryExists (H : ZF V) {w a L W i x : V}
    (hw : omega w) (lad : ladder w a L) (sp : SpacedLadders w a L)
    (word : PhysicalWordBijections w a L W) (ia : i ∈ a) (gx : RealRoster w x) :
    ∃ S, EntryFits w i S ∧ ∀ T, FirstEntry w a L W i x T ↔ T = S := by
  by_cases si : ∃ j, succ j i
  · obtain ⟨j,sj⟩ := si
    have pi : ¬ void i := fun h => h j (succMem sj)
    have nl : ¬ lim i := fun l => l.2 ⟨j,sj⟩
    obtain ⟨U,eU⟩ := bitMasksExist H gx
    have um := (eU U).mpr rfl
    obtain ⟨S,gs,es⟩ := actualPhysicalMaskAt H hw lad sp word ia sj um.1
    refine ⟨S,⟨fun v => (pi v).elim,fun _ => gs,fun l => (nl l).elim⟩,fun T =>
      ⟨?_,fun e => .inr ⟨⟨j,sj⟩,U,um,(es T).mpr e⟩⟩⟩
    rintro (⟨v|l,_⟩|⟨_,V',mv,p⟩)
    · exact (pi v).elim
    · exact (nl l).elim
    · exact (es T).mp (((eU V').mp mv) ▸ p)
  · have il : void i ∨ lim i := Classical.or_iff_not_imp_left.mpr fun v => ⟨v,si⟩
    exact ⟨x,⟨fun _ => gx,fun s => (si s).elim,fun _ => realRosterPaths H hw gx⟩,
      fun T => ⟨fun h => h.elim And.right (fun r => (si r.1).elim),fun e => .inl ⟨il,e⟩⟩⟩

def ChangeAt (a D₀ i S D : V) : Prop :=
  fam D (el a) ∧ ∀ j f, val D j f ↔ j ∈ a ∧ ((j = i ∧ f = S) ∨ (j ≠ i ∧ val D₀ j f))

def changeAtF (a D₀ i S D : Nat) : F :=
  both (rankFamF a D) <| .all <| .all <| iffF (valF (D+2) 1 0) <| both (.mem 1 (a+2)) <|
    alt (both (.eq 1 (i+2)) (.eq 0 (S+2))) (both (.imp (.eq 1 (i+2)) .bot) (valF (D₀+2) 1 0))

theorem changeAtS (s : Nat → V) (a D₀ i S D : Nat) :
    sat (changeAtF a D₀ i S D) s ↔ ChangeAt (s a) (s D₀) (s i) (s S) (s D) := by
  simp only [changeAtF,ChangeAt,andS,rankFamS,sat,iffS,valS,orS,push,Ne,Not]

theorem changeAtExists (H : ZF V) {a D₀ : V} (g : fam D₀ (el a)) (i S : V) :
    ∃ D, ∀ D', ChangeAt a D₀ i S D' ↔ D' = D := by
  obtain ⟨D,gd,ed⟩ := makeGraph (A := el a) (B := fun _ => True) H ⟨a,fun _ => Iff.rfl⟩
    (fun j f => (j = i ∧ f = S) ∨ (j ≠ i ∧ val D₀ j f))
    (ex (both (pairF 1 2 0) (alt (both (.eq 2 3) (.eq 0 4))
      (both (.imp (.eq 2 3) .bot) (valF 5 2 0))))) (push i (push S fun _ => D₀))
    (by intros; simp only [exS,pairS,andS,orS,sat,valS,push,Ne,Not]) (fun _ _ _ _ => trivial) (by
      intro j ja
      by_cases h : j = i
      · exact ⟨S,by intro f; simp [h]⟩
      · obtain ⟨u,eu⟩ := g.2 j ja
        exact ⟨u,by intro f; simp [h,eu]⟩)
  exact ⟨D,fun D' => ⟨fun h => graphValUnique H h.1 gd fun j f =>
    (h.2 j f).trans (ed j f).symm,fun e => e.symm ▸ (show ChangeAt a D₀ i S D from ⟨gd,ed⟩)⟩⟩

theorem changeAtTyped {w a D₀ i S D : V} (rd : RawAddressData w a D₀)
    (fit : EntryFits w i S) (ch : ChangeAt a D₀ i S D) : RawAddressData w a D := by
  have all (j f : V) (v : val D j f) : EntryFits w j f := by
    rcases ((ch.2 j f).mp v).2 with ⟨rfl,rfl⟩|⟨_,v'⟩
    · exact fit
    · exact ⟨rd.base j f v',fun ⟨k,s⟩ => rd.successor j k f v' s,rd.limit j f v'⟩
  exact ⟨ch.1,fun j f v => (all j f v).1,
    fun j k f v s => (all j f v).2.1 ⟨k,s⟩,fun j f v => (all j f v).2.2⟩

theorem firstFreeMap (H : ZF V) {w a L W X i D₀ : V} {S : V → Prop}
    (hw : omega w) (lad : ladder w a L) (sp : SpacedLadders w a L)
    (word : PhysicalWordBijections w a L W) (ia : i ∈ a)
    (raw : ∀ D, D ∈ X ↔ RawAddressData w a D) (d₀ : D₀ ∈ X)
    (src : internal S) (typedS : ∀ x, S x → RealRoster w x) :
    ∃ f, graph f S (el X) ∧ ∀ x D, val f x D ↔ S x ∧
      ∃ U, FirstEntry w a L W i x U ∧ ChangeAt a D₀ i U D := by
  have rd := (raw D₀).mp d₀
  refine makeGraph H src (fun x D => ∃ U, FirstEntry w a L W i x U ∧ ChangeAt a D₀ i U D)
    (ex <| both (pairF 1 2 0) <| ex <| both (firstEntryF 4 5 6 7 8 3 0) (changeAtF 5 9 8 0 1))
    (push w (push a (push L (push W (push i fun _ => D₀)))))
    (by intros; simp only [exS,andS,pairS,firstEntryS,changeAtS,push]) ?_ ?_
  · rintro x D sx ⟨U,u,ch⟩
    obtain ⟨T,fit,et⟩ := firstEntryExists H hw lad sp word ia (typedS x sx)
    exact (raw D).mpr (changeAtTyped rd (((et U).mp u).symm ▸ fit) ch)
  · intro x sx
    obtain ⟨U,_,eu⟩ := firstEntryExists H hw lad sp word ia (typedS x sx)
    obtain ⟨D,ed⟩ := changeAtExists H rd.family i U
    refine ⟨D,fun D' => ⟨?_,fun e => ⟨U,(eu U).mpr rfl,(ed D').mpr e⟩⟩⟩
    rintro ⟨T,t,ch⟩
    exact (ed D').mp (((eu T).mp t) ▸ ch)

end IU4102.Native
