import IU873Padded
/-! The increasing clopen enumeration of an arbitrary prefixed preimage
for the padded program. There is no effective measurability premise. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


def Found (z : Real M) (p i y m : N M) :=
  ∃ r, r < m ∧ IU823FO.Machine.Smallest (accepts z p i) r ∧ bool (tag r (hi p) i) = y

def matchesAt (b y : Real M) (p τ n m : N M) (s : Real M) :=
  lo τ ≤ m ∧ InCyl s τ ∧ ∀ i, i < n → Found (join b s) p i (bit y i) m

def preimage (b y : Real M) (p τ n : N M) (s : Real M) :=
  InCyl s τ ∧ ∀ i, i < n → padded (join b s) p i = bit y i

theorem found_iff (z : Real M) (p i y m : N M) :
    Found z p i y m ↔ Defined z p i ∧ first z p i < m ∧ digit z p i = y := by
  constructor
  · rintro ⟨r,l,d,e⟩
    have h : Defined z p i := ⟨r,d.1⟩
    have eq := (first_spec h).eq d
    exact ⟨h,by rwa [eq],by rwa [digit,eq]⟩
  exact fun ⟨v,l,t⟩ => ⟨_,l,first_spec v,t⟩

theorem matches_mono (b y : Real M) (p τ n : N M) {m k : N M} (l : m ≤ k) (s : Real M) :
    matchesAt b y p τ n m s → matchesAt b y p τ n k s := by
  rintro ⟨u,v,h⟩
  refine ⟨ll u l,v,fun i t => ?_⟩
  obtain ⟨r,a,c,d⟩ := h _ t
  exact ⟨r,tll a l,c,d⟩

theorem matches_union (b y : Real M) (p τ n : N M) (s : Real M) :
    preimage b y p τ n s ↔ ∃ m, matchesAt b y p τ n m s := by
  constructor
  · rintro ⟨c,d⟩
    have inside : Inside (first (join b s) p) :=
      graph_exists (minD (P:=fun u => accepts (join b s) p (asN M u))
        (acceptsD (RV.const _) (Num.const _) (Num.norm (V.root M)).up (Num.norm (V.last _))))
    obtain ⟨k,h⟩ := finite_bound inside n
    refine ⟨plus (lo τ) (S k),leP _ _,c,fun i t => ?_⟩
    have u := d _ t
    have v := pad_binary u
    rw [padded,ite_eq_left v] at u
    exact (found_iff _ _ _ _ _).mpr ⟨v _ (refl _),tll (ltS.mpr (h _ t)) (leQ _ _),u⟩
  rintro ⟨m,_,c,d⟩
  refine ⟨c,fun i t => ?_⟩
  have r : RunsThrough (join b s) p i :=
    fun j l => ((found_iff _ _ _ _ _).mp (d j (llt l t))).1
  rw [padded,ite_eq_left r]
  exact ((found_iff _ _ _ _ _).mp (d i t)).2.2

theorem accepts_local {a b : Real M} {p i m r : N M} (d : Agree a b m)
    (v : r < m) (h : accepts a p i r) : accepts b p i r := by
  refine ⟨h.1,?_,h.2.2⟩
  intro j t x u
  have l := trans (tll u (ll (lo_le _) (look_le _ _))) v
  have q := h.2.1 j t x u
  unfold line at q ⊢
  rwa [d _ l] at q

theorem found_local (p i y m : N M) : Local m (fun z => Found z p i y m) := by
  rintro a b d ⟨r,u,v,e⟩
  exact ⟨r,u,⟨accepts_local d u v.1,fun k l t => v.2 _ l
    (accepts_local (fun j h => (d j h).symm) (trans l u) t)⟩,e⟩

theorem matchesL (b y : Real M) (p τ n m : N M) : Local m (matchesAt b y p τ n m) := by
  rintro s t v ⟨h,u,c⟩
  refine ⟨h,u.transfer (v.mono h),fun i l => found_local _ _ _ _ _ _ ?_ (c i l)⟩
  intro j a
  rcases parity j with ⟨k,rfl|rfl⟩
  · exact (join_spec _ _ _).1.trans (join_spec _ _ _).1.symm
  exact (join_spec _ _ _).2.trans ((v k (llt (leP k k) (trans (next _) a))).trans
    (join_spec _ _ _).2.symm)

theorem matchesD (b y : Real M) (p τ n : N M) : ChoiceDef M (matchesAt b y p τ n) := by
  intro Δ B i z u v
  apply D.and ((Num.const _).le u)
  apply D.and (inCylD v (Num.const _))
  apply D.allN
  let j := Num.norm (V.last B)
  let r := Num.norm (V.last B.up)
  let k := Num.norm (V.last B.up.up)
  let a := IU881.joinV (RV.const b) v
  apply D.imp (j.lt (Num.const _))
  apply D.exN
  apply D.and (r.lt u.up.up)
  apply D.and
  · apply D.and (acceptsD a.up.up (Num.const p) j.up r)
    apply D.allN
    exact (k.lt r.up).imp (acceptsD a.up.up.up (Num.const p) j.up.up k).neg
  exact ((r.look (Num.const _)).look j.up).bool.eq (bitD (RV.const _) j.up)

theorem padded_open (b y : Real M) (p τ n : N M) :
    ∃ E, (∀ k m, stage E k m = matchesAt b y p τ n m) ∧
      ∀ k, OpenAt E k = preimage b y p τ n := by
  obtain ⟨E,h⟩ := pack_stages (matchesD b y p τ n) (matchesL b y p τ n)
    (fun l => matches_mono b y p τ n l)
  refine ⟨E,fun k m => funext fun s => propext (h _ _ s),fun k => funext fun s => propext ?_⟩
  rw [covered,matches_union]
  exact exists_congr fun _ => h k _ _

end IU873.Machine
