import FirstJump.Internal.Shifted.Charts
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


variable {T : N M → N M → Prop} {p q : Fn M}

def prefixEven (w n : N M) := tab n (fun i => bit (sample w) (ev i))

theorem prefixEvenPC (u : Computes (Listing.Null M) p) (v : Computes (Listing.Null M) q) :
    Computes (Listing.Null M) (fun i => prefixEven (p i) (q i)) :=
  Computes.tab (r:=fun i j => bit (sample (p i)) (ev j)) v
    (samplePC (u.ap ident.left) (ident.right.add ident.right))

theorem prefixEven_eq (r a : Real M) (h : ev n ≤ v) :
    prefixEven (Cyl (join r a) v) n = Cyl r n := by
  let w := Cyl (join r a) v
  have e := agreeCyl (sample_mem w)
  have f : Inside (fun j => bit (sample w) (ev j)) :=
    graph_exists (bitD (RV.const (sample w)) ((Num.norm (V.root M)).add (Num.norm (V.root M))))
  have l : Agree (tape (fun j => bit (sample w) (ev j))) r n := by
    intro i p
    rw [f.bit_tape,bit_bool]
    exact (e _ (tll (trans (next _) (evlt p)) h)).symm.trans (join_spec _ _ _).1
  rw [←cyl_eq l,Cyl]
  have y : bit (tape (fun j => bit (sample w) (ev j))) = fun j => bit (sample w) (ev j) :=
    funext (fun _ => (f.bit_tape _).trans (bit_bool ..))
  rw [Cyl,y]; rfl

def request (w i n z : N M) := ask i z (sample (prefixEven w n)) n

theorem request_eq (r a : Real M) (h : ev n ≤ v) (i z : N M) :
    request (Cyl (join r a) v) i n z = ask i z r n := by
  rw [request,prefixEven_eq r a h,ask,ask,←path_local (agreeCyl (sample_mem _))]

theorem response_eq (r a : Real M) (h : S (ev n) < v) :
    bit (sample (Cyl (join r a) v)) (S (ev n)) = bit a n :=
  ((agreeCyl (sample_mem _)) _ h).symm.trans (join_spec _ _ _).2

def Decision (T : N M → N M → Prop) (w q z : N M) :=
  T (request w (lo q) (lo (hi q)) z) (hi (hi q)) →
    bit (sample w) (S (ev (lo q))) = z

theorem impliesPC {o : Fn M} {P Q : N M → Prop} (p : Check o P) (q : Check o Q) :
    Check o (fun z => P z → Q z) :=
  (p.both q.neg).neg.congr fun _ =>
    ⟨fun r a => not_not.mp fun v => r ⟨a,v⟩,fun f t => t.2 (f t.1)⟩

theorem decisionPC (d : Check (bit X) (fun z => T (lo z) (hi z))) (v : N M) :
    Check (bit X) (fun z => Decision T (lo z) (hi z) v) := by
  have u : Computes (Listing.Null M) (fun z => request (lo z) (lo (hi z)) (lo (hi (hi z))) v) :=
    askPC ident.right.left (kon v) (prefixEvenPC ident.left ident.right.right.left)
      ident.right.right.left
  have w := Computes.trans (null_le X) u
  apply impliesPC
  · exact (d.pre (w.pair ident.right.right.right)).congr fun _ => by simp only [lo_cp,hi_cp]
  exact Check.eq (samplePC ident.left (ident.right.left.add ident.right.left).succ) (kon _)

def Fits (T : N M → N M → Prop) (w : N M) :=
  ∀ q, q < lo w → S (ev (lo q)) < lo w ∧ ev (lo (hi q)) ≤ lo w →
    Decision T w q 0 ∧ Decision T w q 1

theorem fitsPC (d : Check (bit X) (fun z => T (lo z) (hi z))) :
    Check (bit X) (Fits T) := by
  apply checkEvery (T:=fun w q => S (ev (lo q)) < lo w ∧ ev (lo (hi q)) ≤ lo w →
    Decision T w q 0 ∧ Decision T w q 1) _ ident.left
  exact impliesPC ((Check.lt (ident.right.left.add ident.right.left).succ ident.left.left).both
    (Check.le (ident.right.right.left.add ident.right.right.left) ident.left.left))
    ((decisionPC d 0).both (decisionPC d 1))

theorem fits_iff (u : ∀ i, bit B i = 1 ↔ ∃ t, T i t) (r a : Real M) :
    Valid B r a ↔ ∀ n, Fits T (Cyl (join r a) n) := by
  constructor
  · rintro h v q _ l
    rw [show lo (Cyl (join r a) v) = v from lo_tab _ _] at l
    simp only [Decision,request_eq r a l.2,response_eq r a l.1]
    exact ⟨fun t => (h _ _).1 ((u _).mpr ⟨_,t⟩),fun t => (h _ _).2 ((u _).mpr ⟨_,t⟩)⟩
  intro h i n
  have y (z : N M) (k : z = 0 ∨ z = 1) (e : Sees B i z r n) : bit a i = z := by
    obtain ⟨t,s⟩ := (u _).mp e
    let q := cp i (cp n t)
    let v := plus (S q) (plus (S (S (ev i))) (ev n))
    have l : S (ev i) < v := tll (next _) (ll (leP _ _) (leQ _ _))
    have g : ev n ≤ v := ll (leQ _ _) (leQ _ _)
    have p := h v q
    rw [show lo (Cyl (join r a) v) = v from lo_tab _ _] at p
    simp only [q,lo_cp,hi_cp,Decision,request_eq r a g,response_eq r a l] at p
    have b := p (tll (next q) (leP _ _)) ⟨l,g⟩
    rcases k with rfl|rfl
    · exact b.1 s
    exact b.2 s
  exact ⟨y 0 (.inl rfl),y 1 (.inr rfl)⟩

theorem closed_names (p : Scans X B) : ClosedCode X (Names B) := by
  obtain ⟨T,d,u⟩ := p
  refine ⟨Fits T,fitsPC d,fun c => ?_⟩
  constructor
  · rintro ⟨r,a,rfl,h⟩
    exact (fits_iff u r a).mp h
  obtain ⟨r,a,rfl⟩ := join_surj c
  exact fun h => ⟨r,a,rfl,(fits_iff u r a).mpr h⟩

theorem name_class (h : Coordinates B) (p : Names B c) :
    ClosedCode c (Names B) :=
  closed_names (name_scans h p (TLe.refl _))

theorem projection_from_name (h : Coordinates B) (p : Names B c) (b : Real M) :
    ClosedCode (join b c) (K b (Names B)) :=
  effective_projection (join_l _ _) (closed_names (name_scans h p (join_r _ _)))

end FirstJump.Internal.Shifted
