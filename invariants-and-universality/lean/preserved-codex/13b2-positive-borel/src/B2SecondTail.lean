import B2ImageHeight
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {J : V.obj → Prop} {i : V.obj}

theorem forcingTail.liftAgain
    (h : forcingTail V (sharpLiteralConstructible V B) J (fun x => x = B) γ)
    (p : markedPacket M α X Y β f B T u τ ρ ξ)
    (g : Generic O S) {δ : (extension M g).obj} (o : (extension M g).Ordinal δ) :
    ∃ k, V.Ordinal k ∧ forcingTail (extension M g) (sharpMarkedGenericImage M g B)
      (checkedTail M g J k) (packetValue M g T) δ := by
  obtain ⟨b,ob,rfl⟩ := sharp_original_no_new_ordinals M g _ o
  obtain ⟨k,d,l⟩ := p.early ob
  have ord (i) (m : J i) := (h.ord i m).1
  refine ⟨k,d.1,?_,h.blocks.move ord d.1 M g,?_,?_⟩
  · rintro _ ⟨i,j,m,rfl⟩
    exact ⟨sharp_checked_ordinal M g (ord i j),
      ((checkInclusion M g).mem _ _).mpr (l _ (ord i j) m)⟩
  · rintro _ ⟨i,j,m,rfl⟩ n s t a b r w e φ
    obtain ⟨s',a',u₀⟩ := a.old
    obtain ⟨t',b',v₀⟩ := b.old
    obtain ⟨a₀,b₀,_⟩ := d.2 _ (ord i j) m
    let R₀ := varies V i (fun x => x = B) s' t'
    have lift : ordMove V B α β R₀ :=
      ⟨h.good _ j n s' t' a' b',.inl ⟨rfl,.inl rfl⟩,.inl ⟨rfl,.inr a₀⟩,
        .inl ⟨rfl,.inr b₀⟩,fun _ q => .inl ⟨rfl,.inr ((ord i j).1 _ a₀ _ q)⟩⟩
    apply p.lift lift g r w _ φ
    intro y
    rcases e y with ⟨eq,old|low⟩|⟨z,v,v'⟩
    · rw [←eq]
      exact old.move _
    · obtain ⟨x,c,k₀⟩ := ((extension_spec M g).1 _ _).mp low
      have t := ord_mem (ord i j) c
      exact .inl ⟨x,x,t,t,.inl ⟨rfl,.inr c⟩,k₀,k₀.trans eq⟩
    exact .inl ⟨_,_,ord _ (a'.1 z).1,ord _ (b'.1 z).1,.inr ⟨z,rfl,rfl⟩,
      (u₀ z).trans v,(v₀ z).trans v'⟩
  rintro _ ⟨i,j,m,rfl⟩
  obtain ⟨U,c,_⟩ := h.cuts _ j
  obtain ⟨a,b,_⟩ := d.2 _ (ord i j) m
  have q := marked_in_cut p c (ord i j) a b
  obtain ⟨Z,e⟩ := c.extendNames (q _ p.fields.1) (q _ p.fields.2.1) g q
  exact ⟨Z,e,e.2.2.2.table⟩

end IU13B2.Dyadic.InternalTree.Loom
