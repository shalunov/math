import IU4101ActualRankQueries

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101NumericBorel IU4101CircuitExtension IU4101RankLocalNOR IU4101ActualRankQueries
open IU4101RawCoordinates IU4101RawPayload IU4101RawNameCircuit IU4101SignedBasis IU4101FiniteBasis
open IU4101UniformRankEquations IU4101LimitLocation IU4101LimitDigitBorel IU4101LimitSlotBorel
open IU4101TypedWords IU4102.Native Classical
noncomputable section
namespace IU4101ActualLimitNOR
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 38000000
set_option maxRecDepth 13000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

variable {P : RawPlan M} {C R B E : M.obj}

def fitsBad (P : RawPlan M) (R B E : M.obj) : Block P R (query P B E) :=
  andB (staticB (fun _ q => hi q < lo (hi (lo q))) (fun _ dq => dq.hi.lt dq.lo.hi.lo) (query_code P B E))
    (notB (pull (rawB P R B E)
      (fun q => cp (lo (lo (lo q))) (cp (hi q) (look (hi (lo q)) (hi q))))
      (fun d => d.lo.lo.lo.cp (d.hi.cp (d.lo.hi.look d.hi)))))

def fitsB (P : RawPlan M) (R B E : M.obj) := notB (existsB (fitsBad P R B E))

theorem fits_read (basis : Refined P C R) {r : N M} (ok : active P r)
    (lu : IU4102.lim (rank P.I r)) {D : M.obj} (dx : M.mem D P.X) (a : N M) :
    Denotes (fitsB P R B E) D r a ↔
      ∀ n : N M, n < lo (hi a) →
        read M (rawPath (rank P.I r) D (lo (lo a))) n.v = (look (hi a) n).v := by
  let u := rank P.I r
  have ua : M.mem u P.a := active_mem ok
  have qread (q : N M) : Denotes (fitsBad P R B E) D r q ↔
      hi q < lo (hi (lo q)) ∧
      read M (rawPath u D (lo (lo (lo q)))) (hi q).v ≠ (look (hi (lo q)) (hi q)).v := by
    unfold fitsBad
    rw [and_read,not_read]
    change Denotes (staticB (fun _ q => hi q < lo (hi (lo q))) (fun _ dq => dq.hi.lt dq.lo.hi.lo)
      (query_code P B E)) D r q ∧ ¬ Denotes (rawB P R B E) D r
      (cp (lo (lo (lo q))) (cp (hi q) (look (hi (lo q)) (hi q)))) ↔ _
    rw [raw_read basis ok dx]
    refine and_congr (static_read basis _ _ _ D dx r q) (not_congr ?_)
    simp only [lo_cp,hi_cp]
    have found := exact_raw_limit_test P ua lu dx
      (cp (cp (lo (lo (lo q))) (hi q)) (look (hi (lo q)) (hi q)))
    simpa only [IU4101LimitDigitBorel.digit,lo_cp,hi_cp] using found
  unfold fitsB
  rw [not_read,exists_read]
  constructor
  · intro h n hn
    exact Classical.byContradiction fun hn' => h ⟨cp a n,lo_cp _ _,
      (qread _).mpr (by simpa only [lo_cp,hi_cp] using And.intro hn hn')⟩
  · rintro h ⟨q,e,m⟩
    have v := (qread q).mp m
    exact v.2 (by simpa only [e] using h (hi q) (by simpa only [e] using v.1))

def dynamicRung (P : RawPlan M) (L : M.obj) (r n : N M) :=
  rung L (rank P.I r) n

theorem dynamic_rung_code (P : RawPlan M) (L : M.obj) {r n : Γ → N M}
    (dr : Num A r) (dn : Num A n) :
    V A (fun a => dynamicRung P L (r a) (n a)) :=
  ((V.const L).rd (rank_code (V.const P.I) dr)).rd dn.v

def wordMatches (P : RawPlan M) (L W : M.obj) (r a : N M) :=
  lo (hi a) = S (lo (hi (lo a))) ∧
    asN M (read M (wordBank W (dynamicRung P L r (lo (hi (lo a))))) (numericWord (hi a))) = hi (hi (lo a))

theorem word_matches_code (P : RawPlan M) (L W : M.obj) : NumRel (wordMatches P L W) := by
  intro Γ A r a dr da
  exact (da.hi.lo.eq da.lo.hi.lo.s).and
    ((Num.norm ((word_bank_code W (dynamic_rung_code P L dr da.lo.hi.lo)).rd
      (numeric_word_code da.hi))).eq da.lo.hi.hi)

def slotB (P : RawPlan M) (R B E L W : M.obj) :=
  existsB (andB (fitsB P R B E) (staticB (wordMatches P L W) (word_matches_code P L W) (query_code P B E)))

theorem slot_read (basis : Refined P C R) {L W : M.obj} {r : N M} (ok : active P r)
    (lu : IU4102.lim (rank P.I r)) {D : M.obj} (dx : M.mem D P.X) (a : N M) :
    Denotes (slotB P R B E L W) D r a ↔
      asN M (address L W (rank P.I r) (rawPath (rank P.I r) D (lo a)) (lo (hi a))) = hi (hi a) := by
  let u := rank P.I r
  unfold slotB
  rw [exists_read]
  constructor
  · rintro ⟨v,hv,h⟩
    have fit := (fits_read basis ok lu dx v).mp ((and_read _ _ _ _ _).mp h).1
    have ⟨len,num⟩ := (static_read basis (wordMatches P L W) (word_matches_code P L W)
      (query_code P B E) D dx r v).mp ((and_read _ _ _ _ _).mp h).2
    let p := rawPath u D (lo a)
    let n := lo (hi a)
    have len' : lo (hi v) = S n := by simpa only [hv,n] using len
    have ww := raw_word_spec (raw_path_typed P (active_mem ok) lu dx (lo a)) n
    have eq : numericWord (hi v) = word p n := by
      apply IU311Internal.On.ext (len' ▸ (numeric_word_spec (hi v)).1) ww.1.1
      intro j hj
      let k : N M := ⟨j,IU311Internal.bounded_nat _ _ hj⟩
      have hk : k < lo (hi v) := len'.symm ▸ hj
      have a₀ := (numeric_word_spec (hi v)).2 k hk
      have a₁ := ww.2 k hj
      have e : read M p k.v = (look (hi v) k).v := by simpa only [hv,p] using fit k hk
      exact a₀.trans (e.symm.trans a₁.symm)
    simpa only [dynamicRung,hv,p,n,address,eq] using num
  · intro h
    let p := rawPath u D (lo a)
    let n := lo (hi a)
    have ww := raw_word_spec (raw_path_typed P (active_mem ok) lu dx (lo a)) n
    obtain ⟨v,len,e⟩ := IU4101TypedWords.word_complete (fun j : N M => j.v) (fun d => d.v) ww.1
    have ee : numericWord v = word p n := e
    refine ⟨cp a v,lo_cp _ _,(and_read _ _ _ _ _).mpr ⟨?_,?_⟩⟩
    · apply (fits_read basis ok lu dx _).mpr
      intro j jv
      have h' : j < lo v := by simpa only [hi_cp] using jv
      have left := (numeric_word_spec v).2 j h'
      have right := ww.2 j (len ▸ h')
      rw [ee] at left
      simpa only [lo_cp,hi_cp,p] using right.symm.trans left
    · apply (static_read basis (wordMatches P L W) (word_matches_code P L W)
        (query_code P B E) D dx _ _).mpr
      refine ⟨by simpa only [lo_cp,hi_cp,n] using len,?_⟩
      simpa only [lo_cp,hi_cp,dynamicRung,ee,p,n,address] using h

def rungLink (P : RawPlan M) (L : M.obj) (r a q : N M) :=
  rank P.I (lo q) = dynamicRung P L r (lo (hi a)) ∧
    lo (hi q) = lo (hi (hi a)) ∧ hi (hi q) = hi (hi (hi a))

theorem rung_link_code (P : RawPlan M) (L : M.obj) : TriCode (rungLink P L) := by
  intro Γ A r a q dr da dq
  exact ((rank_code (V.const P.I) dq.lo).eq (dynamic_rung_code P L dr da.hi.lo)).and
    ((dq.hi.lo.eq da.hi.hi.lo).and (dq.hi.hi.eq da.hi.hi.hi))

def rungB (P : RawPlan M) (R B E L : M.obj) : Block P R (query P B E) :=
  callSome (rungLink P L) (rung_link_code P L) (query_code P B E)

theorem rung_read {L W T D : M.obj} {r : N M}
    (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (space : RawAddressLayout M.omega P.a L W T)
    (ok : active P r) (lu : IU4102.lim (rank P.I r)) (a : N M) :
    Denotes (rungB P R B E L) D r a ↔
      Eqv B E (dynamicRung P L r (lo (hi a))) D (lo (hi (hi a))) (hi (hi (hi a))) := by
  unfold rungB
  rw [call_some_read]
  constructor
  · rintro ⟨q,⟨_,h₀,h₁,h₂⟩,_,eq⟩
    exact h₀ ▸ h₁ ▸ h₂ ▸ eq
  · intro e
    let n := lo (hi a)
    have ua : M.mem (rank P.I r) P.a := active_mem ok
    obtain ⟨s,ns⟩ := (space.omegaSlots _ ua lu n.v).mpr n.ok
    have eq : dynamicRung P L r n = s := IU4101LimitLocation.rung_read lad ns
    have below := ladderRankBelow lad ns
    obtain ⟨z,zs,zok⟩ := index_at P (ha.1 _ ua _ below)
    refine ⟨cp z (hi (hi a)),⟨?_,?_⟩,?_⟩
    · have t : M.mem s (rank P.I r) := below
      simpa only [Prior,lo_cp,zs] using t
    · exact ⟨by simpa only [lo_cp,zs,n] using eq.symm,by simp only [hi_cp],by simp only [hi_cp]⟩
    · simpa only [query,lo_cp,hi_cp,zs,zok,true_and,n,eq] using e

def limitBad (P : RawPlan M) (R B E L W : M.obj) : Block P R (query P B E) :=
  andB
    (pull (slotB P R B E L W) (fun a => cp (lo (lo a)) (cp (lo (hi a)) (lo (hi (hi a)))))
      (fun d => d.lo.lo.cp (d.hi.lo.cp d.hi.hi.lo)))
    (andB
      (pull (slotB P R B E L W) (fun a => cp (hi (lo a)) (cp (lo (hi a)) (hi (hi (hi a)))))
        (fun d => d.lo.hi.cp (d.hi.lo.cp d.hi.hi.hi)))
      (notB (rungB P R B E L)))

def limitB (P : RawPlan M) (R B E L W : M.obj) := notB (existsB (limitBad P R B E L W))

theorem limit_read (basis : Refined P C R) {L W T D : M.obj} {r : N M}
    (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (space : RawAddressLayout M.omega P.a L W T)
    (ok : active P r) (lu : IU4102.lim (rank P.I r))
    (dx : M.mem D P.X) (a : N M) :
    Denotes (limitB P R B E L W) D r a ↔ ∀ n : N M,
      Eqv B E (rung L (rank P.I r) n) D
        (asN M (address L W (rank P.I r) (rawPath (rank P.I r) D (lo a)) n))
        (asN M (address L W (rank P.I r) (rawPath (rank P.I r) D (hi a)) n)) := by
  let u := rank P.I r
  let loc (k n : N M) := asN M (address L W u (rawPath u D k) n)
  have bad (q : N M) : Denotes (limitBad P R B E L W) D r q ↔
      loc (lo (lo q)) (lo (hi q)) = lo (hi (hi q)) ∧
        loc (hi (lo q)) (lo (hi q)) = hi (hi (hi q)) ∧
        ¬ Eqv B E (dynamicRung P L r (lo (hi q))) D (lo (hi (hi q))) (hi (hi (hi q))) := by
    unfold limitBad
    rw [and_read,and_read,not_read]
    change Denotes (slotB P R B E L W) D r (cp (lo (lo q)) (cp (lo (hi q)) (lo (hi (hi q))))) ∧
      Denotes (slotB P R B E L W) D r (cp (hi (lo q)) (cp (lo (hi q)) (hi (hi (hi q))))) ∧
      ¬ Denotes (rungB P R B E L) D r q ↔ _
    rw [slot_read basis ok lu dx,slot_read basis ok lu dx,rung_read lad ha space ok lu]
    simp only [loc,u,lo_cp,hi_cp]
  unfold limitB
  simp only [not_read,exists_read,bad]
  constructor
  · intro no n
    exact Classical.byContradiction fun h => no ⟨cp a (cp n (cp (loc (lo a) n) (loc (hi a) n))),
      lo_cp _ _,by simpa only [lo_cp,hi_cp,true_and,loc,dynamicRung] using h⟩
  · rintro h ⟨q,e,l,r',n⟩
    exact n (l ▸ r' ▸ (by simpa only [e,loc,dynamicRung] using h (lo (hi q))))

end IU4101ActualLimitNOR
