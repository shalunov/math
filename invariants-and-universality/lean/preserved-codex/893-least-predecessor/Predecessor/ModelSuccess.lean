import Predecessor.ModelPrice

/-! Three internal eventualities, followed by the first-success search.
The index charged at level n is the actual canonical prefix of G. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Internal.Shifted (hundred two)
open FirstJump.Internal.Estimates (compact_union)
variable {P T : Real M → Prop} {m n a b t : N M}

open LeastPredecessor.Internal (enough pieces request piecesD piecesR piecesL samples_eventually
  requestD sample_count search_success cover cover_code cover_carries upperAt upper_avoid)
variable {l : N M}

def certified (A G : Real M) (e w l k h t : N M) :=
  pieces (hi (hi e)) (lo e) (lo (hi e)) A G w l (request G k h) t

def byTime (A G : Real M) (e w l k h : N M) (r : Real M) :=
  ∃ t, ∀ n, t ≤ n → certified A G e w l k h n r

def byLength (A G : Real M) (e w l k : N M) (r : Real M) :=
  ∃ b, ∀ h, b ≤ h → byTime A G e w l k h r

theorem byTimeD {X : Γ → Real M} {I J : Γ → N M} (A G : Real M) (e w l : N M)
    (k : Num C I) (h : Num C J) (r : RV C X) :
    D C (fun z => byTime A G e w l (I z) (J z) (X z)) := by
  apply D.exN
  apply D.allN
  let n := Num.norm (V.last C.up)
  exact ((Num.norm (V.last C)).up.le n).imp (piecesD _ _ _ _ _ (RV.const G)
    (Num.const l) (requestD (RV.const G) k.up.up h.up.up) n r.up.up)

theorem byLengthD (A G : Real M) (e w l : N M) : ChoiceDef M (byLength A G e w l) := by
  intro Γ C I X k r
  apply D.exN
  apply D.allN
  let h := Num.norm (V.last C.up)
  exact ((Num.norm (V.last C)).up.le h).imp (byTimeD A G e w l k.up.up h r.up.up)

theorem common_stages (ad : AD M) (p : NearFull (failure A G e) w) (l : N M) :
    ∃ k h t, NearFull (certified A G e w l k h t) w := by
  obtain ⟨k,b⟩ := fix_stage ad
    (fun r => (failureD A G (Num.const e) r).and (inCylD r (Num.const w)))
    (within_sample p) (byLengthD A G e w l) (by
      rintro r ⟨⟨v,z,c,d,y,_,u⟩,hw⟩
      exact samples_eventually hw c d y u l)
  have f : ChoiceDef M (byTime A G e w l k) :=
    fun h r => byTimeD A G e w l (Num.const k) h r
  obtain ⟨h,g⟩ := fix_stage ad (fun r => byLengthD A G e w l (Num.const k) r)
    b f (fun _ => id)
  have z : ChoiceDef M (certified A G e w l k h) :=
    fun t r => piecesD _ _ _ _ _ (RV.const G) (Num.const l) (Num.const _) t r
  exact ⟨k,h,fix_stage ad (fun r => f (Num.const h) r) g z (fun _ => id)⟩

theorem common_enough (ad : AD M) (p : NearFull (failure A G e) w) (l : N M) :
    ∃ k h t, enough (hi (hi e)) (lo e) (lo (hi e)) A G w l (request G k h) t := by
  obtain ⟨k,h,t,y⟩ := common_stages ad p l
  let T := certified A G e w l k h t
  have d : Region M T := piecesR _ _ _ _ _ _ _ _ _
  have g : Local (plus t (lo w)) T := piecesL _ _ _ _ _ _ _ _ _
  have u : Fraction w (plus t (lo w)) T := nine_tenths y d g (leQ _ _) (fun _ => id)
  exact ⟨k,h,t,(count_iff (T:=T) (w:=w) t (fun _ a => a.1)).mp u⟩

def searches (A : Real M) (e w : N M) := cover (hi (hi e)) (lo e) (lo (hi e)) A w

theorem searches_open (A : Real M) (e w n : N M) :
    EffectiveOpen A (searches A e w n) := by
  obtain ⟨U,d,h⟩ := cover_code (hi (hi e)) (lo e) (lo (hi e)) A w
  obtain ⟨f,c,r⟩ := FirstJump.Minima.Internal.uniform_of_le d
  exact ⟨f,U,n,c,r,fun x => (h n x).symm⟩

theorem searches_near (ad : AD M) (p : NearFull (failure A G e) w) (n t : N M)
    (addr : InCyl G t) : ∃ X, InCyl X t ∧ searches A e w n X := by
  obtain ⟨k,h,b,q⟩ := common_enough ad p (plus n (S (Cyl G (lo t))))
  obtain ⟨z,m,u⟩ := search_success q
  exact ⟨_,addr.transfer (u _ (sample_mem _)),_,z,m,sample_mem _⟩

theorem searches_hit (ad : AD M) (g : OneGeneric A G) (p : NearFull (failure A G e) w)
    (n : N M) : searches A e w n G := by
  apply byContradiction
  intro h
  obtain ⟨t,s⟩ := misses_prefix g (searches_open A e w n) h
  obtain ⟨X,a,b⟩ := searches_near ad p n (Cyl G t) (own G t)
  exact s X (agreeCyl a) b

end LeastPred.Internal
