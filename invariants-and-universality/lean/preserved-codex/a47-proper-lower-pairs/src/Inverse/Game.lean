import Inverse.Stages
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ : N M → Real M} {h : Fn M}

def screened (c : Fn M) (i : N M) :=
  if cp (lo i) (hi i) = i then c i else cp 0 (cp 0 0)

def bans (Y : Real M) (c : Fn M) (n : N M) :=
  if n = 0 then 0 else cp (bit Y (pred n)) (screened c (pred n))

theorem bansPC (u : Computes (bit Y) c) : Computes (bit Y) (bans Y c) := by
  have t : Computes (bit Y) (screened c) :=
    (Check.eq (ident.left.pair ident.right) ident).choose u (kon _)
  exact ident.ifz (kon 0) (((self (bitIn Y)).ap ident.prev).pair (t.ap ident.prev))

theorem bans_bits (Y : Real M) (c : Fn M) : responseBits (bans Y c) = bit Y := by
  funext i
  simp only [responseBits,bans,ite_eq_right (sn _),lo_cp,pred_s]

theorem bans_at (Y : Real M) (c : Fn M) (i j : N M) :
    later (bans Y c) (cp i j) = clip (c (cp i j)) := by
  simp only [later,bans,ite_eq_right (sn _),hi_cp,pred_s,screened,lo_cp,ite_true]

theorem clip_empty (k : N M) : Legal (clip (cp 0 (cp 0 0))) k := by
  have z (w : N M) : ¬ Mask (clip (cp 0 (cp 0 0))) w := by
    intro l
    obtain ⟨x,_,⟨v,h,_⟩,_⟩ := (clip_spec _ _).mp l
    simp only [lo_cp,hi_cp] at h
    exact empty_mask _ h
  intro n
  have e (u) : ¬Slot (finiteOpen (clip (cp 0 (cp 0 0)))) k n u := by
    rintro ⟨_,_,_,⟨_,_,w,_,m,_⟩,_⟩
    exact z _ ((finiteOpen_mark _ _ _).mp m)
  exact ⟨M.empty,fun u h => (e u h).elim,fun u _ h => (e u h).elim⟩

theorem bans_legal (Y : Real M) (p : ∀ i j, Legal (clip (c (cp i j))) (rate (S 1) (cp i j))) :
    LegalPlay (S 1) (ev 1) (bans Y c) := by
  constructor
  · intro n
    rw [bans,ite_eq_left rfl]
    have q : charge (finiteOpen (0 : N M)) 0 n = 0 := by
      apply Card.value
      apply Card.zero
      rintro _ ⟨_,_,_,_,m,_⟩
      exact empty_mask _ ((finiteOpen_mark _ _ _).mp m)
    rw [q,zero_stretch]
    exact zle _
  intro i
  by_cases v : cp (lo i) (hi i) = i
  · have t := p (lo i) (hi i)
    rw [←bans_at Y,v] at t
    exact t
  simp only [later,bans,ite_eq_right (sn _),hi_cp,pred_s,screened,ite_eq_right v]
  exact clip_empty _

def timed (D₀ : N M → Real M) (f a : Fn M) := ∀ i j,
  j ≤ a (cp i j) ∧ ∃ v, Reaches (D₀ (cp i (f i))) 0 (laterRate i j) v (a (cp i j)) ∧
  Cap (D₀ (cp i (f i))) (laterRate i j) (S v)

theorem parcel_legal (d : Table D₀ h) (b : ∀ i, Cap (D₀ (cp i (f i))) (rate (S 1) (cp i 0)) 1)
    (q : timed D₀ f a) (Y : Real M) :
    LegalPlay (S 1) (ev 1) (bans Y (parcel h f a)) := by
  apply bans_legal
  intro i j
  rcases casesN j with rfl|⟨l,rfl⟩
  · exact (parcel_start d a f i).legal (stageR _ _ _) (stageL _ _ _) (b i _)
  obtain ⟨v,p,y⟩ := (q i l).2
  obtain ⟨g,c⟩ := cutTail p y (a (cp i (S l)))
  exact (parcel_more d a f i l).legal (tailR _ _ _ _) g c

theorem parcel_trap (d : Table D₀ h) (q : timed D₀ f a) (v : Inside a)
    (Y : Real M) (w : ¬ passesRows D₀ Z) : Trapped (bans Y (parcel h f a)) Z := by
  obtain ⟨i,p⟩ := Classical.not_forall.mp w
  let U := D₀ (cp i (f i))
  have l : OpenAt U 0 Z := not_not.mp fun k => p ⟨f i,k⟩
  obtain ⟨n,b⟩ := (covered _ _ _).mp l
  obtain ⟨j,s,t⟩ := Machine.least (P:=fun j => stage U 0 (a (cp i j)) Z)
    (stageD (RV.const _) (Num.const _) ((FnV.fixed v).call
      ((Num.const i).cp (Num.norm (V.root M)))) (RV.const _))
    ⟨n,stage_mono (q i n).1 _ b⟩
  right
  refine ⟨cp i j,?_⟩
  rw [bans_at]
  rcases casesN j with rfl|⟨m,rfl⟩
  · exact ((parcel_start d a f i).bans (stageL _ _ _) _).mpr s
  obtain ⟨u,l,r⟩ := (q i m).2
  exact ((parcel_more d a f i m).bans (cutTail l r _).1 _).mpr ⟨s,t m (next _)⟩

end Inverse
