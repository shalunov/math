import HiddenLC.Colors
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace HiddenLC.Internal
open CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}
open Listing.Path (atTime timeD)
open FirstJump.Prescribed.Internal (OneGeneric)
open Representation (indexed)
open Reading Listing.Lottery Listing.Lottery.Shift
variable {P₁ Q₁ : Real M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}
variable {L₀ : Series M} {u' v z t h l r : N M}

variable {g : Grid n w} {i₀ : N M}

def Avoids (g : Grid n w) (a : Fn M) (m c s : N M) :=
  ∀ i, i < m → g.get s (a i) ≠ c

theorem avoidsD (g : Grid n w) (f : Inside a) (m : N M) :
    SeqDef M (Avoids g a m) := by
  intro Γ C I J i s
  apply D.allN
  let j := Num.norm (V.last C)
  exact (j.lt (Num.const _)).imp
    ((g.getD s.up ((FnV.fixed f).call j)).eq i.up).neg

/-- Switch exactly one cell to the missing colour. The original entry
together with the changed ticket recovers the ticket and its cell. -/
theorem miss_color {g : Grid n (pow h)} (f : Inside a) (c : i₀ < pow h)
    (v : ∀ i, i < pow (plus r h) → a i < n)
    (inj : ∀ i j, i < pow (plus r h) → j < pow (plus r h) → a i = a j → i = j) :
    Rare (volume (pow h) n) r (Avoids g a (pow (plus r h)) i₀) := by
  let m := pow (plus r h)
  let w := pow h
  have d : LocalPred M (Avoids g a m i₀) := SeqDef.row (avoidsD g f m) i₀
  have b : times m (tally (Avoids g a m i₀) (volume w n)) ≤ times w (volume w n) := by
    have t := copies_card (Z:=fun s => Avoids g a m i₀ s ∧ s < volume w n)
      (fun s => (d s).and (s.lt (Num.const _))) (tally_card d _) m
    let F := fun z => cp (g.get (hi z) (a (lo z))) (g.set (hi z) (a (lo z)) i₀)
    have e : Inside F := by
      let i := Num.norm (V.root M)
      let j := (FnV.fixed f).call i.lo
      exact graph_exists ((g.getD i.hi j).cp (g.setD i.hi j (Num.const _)))
    apply t.le (copies_card (Z:=fun s => s < volume w n)
      (fun s => s.lt (Num.const _)) (segment_card _) w) e
    · rintro _ ⟨i,s,l,⟨_,u⟩,rfl⟩
      unfold F
      rw [lo_cp,hi_cp]
      exact ⟨_,_,g.good u (v _ l),(g.switch u _ c).1,rfl⟩
    rintro _ _ ⟨i,s,l,⟨_,u⟩,rfl⟩ ⟨j,s',l',⟨q',u'⟩,rfl⟩ y
    simp only [F,lo_cp,hi_cp] at y
    obtain ⟨b,d⟩ := cp_inj y
    have z : i = j := by
      apply inj _ _ l l'
      apply byContradiction; intro a
      have t := g.selected u (v _ l) c
      rw [d,g.other u' (v _ l) a c] at t
      exact q' _ l t
    subst j
    have x := g.undo u (v i l) c
    rw [d,b,g.undo u' (v i l) c] at x
    rw [x]
  unfold m w at b
  rw [power_left,power_left,stretch_assoc] at b
  exact cancel_stretch b

def trials (r h : N M) := pow (plus (plus r h) h)

theorem miss_any (g : Grid n (pow h)) (f : Inside a)
    (v : ∀ i, i < trials r h → a i < n)
    (inj : ∀ i j, i < trials r h → j < trials r h → a i = a j → i = j) :
    Rare (volume (pow h) n) r
      (fun s => ∃ i, i < pow h ∧ Avoids g a (trials r h) i s) :=
  rare_union (avoidsD _ f _) fun _ c => miss_color f c v inj

def Encodes (a : Fn M) (k x t : N M) :=
  lo t = k ∧ ∀ v, Level k v → indicates t v = a (look x v)

theorem encodesD (f : Inside a) (k : Num C I) (x : Num C J) (t : Num C K₀) :
    D C (fun z => Encodes a (I z) (J z) (K₀ z)) := by
  apply D.and (t.lo.eq k)
  apply D.allN
  let v := Num.norm (V.last C)
  exact (levelD k.up v).imp ((t.hi.up.look v).eq ((FnV.fixed f).call (x.up.look v)))

theorem encode_ok (f : Inside a) (k x : N M) : Encodes a k x (minim (Encodes a k x)) := by
  apply (min_spec (P:=Encodes a k x) (fun t => encodesD f (Num.const _) (Num.const _) t) _).1
  let g := fun v => a (look x v)
  have y : Inside g := graph_exists ((FnV.fixed f).call ((Num.const _).look (Num.norm (V.root M))))
  refine ⟨cp k (tab (slots k) g),lo_cp _ _,fun v t => ?_⟩
  rw [indicates,hi_cp,look_tab y (slot_bound t)]

def colorSeries (h : N M) (f : Inside a) : Series M where
  tickets k := volume (pow h) (slots k)
  table z := minim (Encodes a (lo z) ((canon (slots (lo z)) (pow h)).enumer (hi z)))
  ticketsIn := graph_exists (volumeD (Num.const _) (slotsD (Num.norm (V.root M))))
  tableIn := by
    let i := Num.norm (V.root M)
    apply graph_exists
    apply minD (P:=fun z => Encodes a (lo (asN M z))
      ((canon (slots (lo (asN M z))) (pow h)).enumer (hi (asN M z))))
    exact encodesD f i.lo.up (canonD (slotsD i.lo.up) (Num.const _) i.hi.up) (Num.norm (V.last _))
  nonempty _ := volume_positive _ (pow_pos _)

theorem color_spec (f : Inside a) (h k s : N M) :
    Encodes a k ((canon (slots k) (pow h)).enumer s) ((colorSeries h f).table (cp k s)) := by
  have z (u : N M) : Encodes a (lo u) ((canon (slots (lo u)) (pow h)).enumer (hi u))
      ((colorSeries h f).table u) := encode_ok f _ _
  have t := z (cp k s)
  rw [lo_cp,hi_cp] at t
  exact t


end HiddenLC.Internal
