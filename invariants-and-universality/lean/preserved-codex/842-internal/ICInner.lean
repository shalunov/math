import ICUpper

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {K A m C R r s t D H : V}
def innerCode (w C m A a b : V) :=
  ∃ K r, compact w C K ∧ sub K A ∧ G m K r ∧ G r a b

namespace ZF
variable (h : ZF z w)
include h

theorem emptyCompact (C : V) : compact w C z :=
  ⟨fun _ x => (h.empty _ x).elim,C,h.openFull C,fun _ => ⟨fun x => ⟨x,h.empty _⟩,And.left⟩⟩

theorem compactSequence (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (A : V) :
    ∃ f, fn f (N w) (compact w C) ∧ (∀ i b, G f i b → sub b A) ∧
    ∀ a b, innerCode w C m A a b → ∃ i K r, G f i K ∧ G m K r ∧ G r a b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨g,ig,_⟩ := h.opNatPair
  obtain ⟨B,hB⟩ := h.compactSet C
  let P := fun i K => sub K A ∧ ∀ a b, link g a b i → innerCode w C m A a b →
    ∃ r, G m K r ∧ G r a b
  obtain ⟨T,_,pT⟩ := h.relSet w B P (by fm)
  obtain ⟨f,ff,pf⟩ := h.choiceCompact ad cantor T (by
    intro i ni
    by_cases ex : ∃ a b, link g a b i ∧ innerCode w C m A a b
    · obtain ⟨a,b,li,K,r,ck,ka,kr,ab⟩ := ex
      refine ⟨K,ck,(pT _ _).mpr ⟨ni,(hB _).mpr ck,ka,?_⟩⟩
      intro c d ti _
      obtain ⟨ac,bd⟩ := linkInjective ig li ti
      exact ⟨r,kr,by rw [← ac,← bd]; exact ab⟩
    · exact ⟨z,h.emptyCompact C,(pT _ _).mpr ⟨ni,(hB _).mpr (h.emptyCompact C),
        fun _ x => (h.empty _ x).elim,fun a b l t => (ex ⟨a,b,l,t⟩).elim⟩⟩)
  refine ⟨f,ff,fun _ _ u => ((pT _ _).mp (pf _ _ u)).2.2.1,?_⟩
  intro a b ab
  obtain ⟨_,_,_,_,kr,ga⟩ := id ab
  obtain ⟨na,nb,_⟩ := (lm.1.typed kr).2.1.typed ga
  obtain ⟨i,li⟩ := h.linkExists ig na nb
  obtain ⟨K,ik⟩ := ff.val (linkNat ig li)
  obtain ⟨r,kr',gr⟩ := ((pT _ _).mp (pf _ _ ik)).2.2.2 a b li ab
  exact ⟨i,K,r,ik,kr',gr⟩

theorem innerBound (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (A : V) :
    ∃ B x, sub B A ∧ G m B x ∧
      ∀ K r, compact w C K → sub K A → G m K r → sub r x := by
  obtain ⟨f,ff,inc,full⟩ := h.compactSequence ad cantor lm A
  obtain ⟨B,db,ub⟩ := (h.borelField C).unions f (ff.toRange fun _ k => h.compactBorel k)
  obtain ⟨x,bx⟩ := lm.1.val db
  refine ⟨B,x,?_,bx,?_⟩
  · intro t tb
    obtain ⟨i,b,_,ib,bt⟩ := (ub _).mp tb
    exact inc i b ib _ bt
  intro K r ck ka kr
  apply h.compareCuts (lm.1.typed kr).2 (lm.1.typed bx).2
  intro p pr
  obtain ⟨i,b,s,ib,bs,sg⟩ := full _ _ ⟨K,r,ck,ka,kr,pr⟩
  have bb : sub b B := fun _ t => (ub _).mpr ⟨i,b,(ff.typed ib).1,ib,t⟩
  exact G.liftSub (h.lawMono (h.borelField C) lm bs bx bb) sg

theorem rawBrackets (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (ac : sub A C) :
    ∃ r, brackets m A r := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨D,defn⟩ := h.sep C (fun t => ¬e t A) (by fm)
  have F := h.borelField C
  obtain ⟨a,x,aa,ma,ix⟩ := h.innerBound ad cantor lm A
  obtain ⟨b,y,bd,mb,iy⟩ := h.innerBound ad cantor lm D
  obtain ⟨c,dc,bc⟩ := F.compl b (lm.1.typed mb).1
  obtain ⟨r,mc⟩ := lm.1.val dc
  have Ac : sub A c := fun t ta => (bc _).mpr ⟨ac _ ta,fun tb => ((defn _).mp (bd _ tb)).2 ta⟩
  have cx := (lm.1.typed ma).2
  have cy := (lm.1.typed mb).2
  obtain ⟨s,ps,_⟩ := h.plusExists cx cy
  obtain ⟨t,ct⟩ := lm.1.val F.full
  have ts : sub t s := by
    by_contra no
    obtain ⟨i,j,p,q,ni,nj,ip,jq,pq⟩ := h.upperOffers cx cy (lm.1.typed ct).2 ps no
    rcases h.compactDichotomy ad cantor lm A p q (lt_of_le_of_lt (Q.nonneg i) ip)
      (lt_of_le_of_lt (Q.nonneg j) jq) ct pq with ⟨K,r,ck,ka,kr,ge⟩|⟨K,r,ck,kd,kr,ge⟩
    · exact ni (G.liftSub (ix _ _ ck ka kr) (ge i ip))
    · have subd : sub K D := fun t tk => (defn t).mpr ⟨ck.1 t tk,kd _ tk⟩
      exact nj (G.liftSub (iy _ _ ck subd kr) (ge j jq))
  have cr := (lm.1.typed mc).2
  have rx := h.cashCancel cr cx cy (h.cashComm cy cr (complementAdd F lm mb mc ct bc)) ps ts
  have eq := h.antisymm rx (h.lawMono F lm ma mc (aa.trans Ac))
  exact ⟨x,a,c,ma,eq ▸ mc,aa,Ac⟩

theorem internalTrace (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (ac : sub A C) :
    ∃! r, completed z m A r := by
  obtain ⟨r,br⟩ := h.rawBrackets ad cantor lm ac
  have c := (h.brackets_iff_completed (h.borelField C) lm ac).mp br
  exact ⟨r,c,fun _ d => h.completedUnique (h.borelField C) lm ac d c⟩

end ZF
end IU842
