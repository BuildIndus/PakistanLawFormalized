import Godel.Syntax
import PkLaw.Constitution

/-! Selected rules in the National Assembly edition amended up to 21 November
2025. An anchor cites the printed hierarchy, not a finding that a one-time
power remains available. Quotes preserve extraction brackets and spelling.
The `prov` field is an English or structured reading, not part of the quote. -/

namespace Godel

set_option Elab.async false

def NA_TOTAL : Nat := 336
def SENATE_TOTAL : Nat := 96
def JOINT_TOTAL : Nat := NA_TOTAL + SENATE_TOTAL
def JCP_TOTAL : Nat := 13
def SPECIAL_COMM_TOTAL : Nat := 12
def SPECIAL_COMM_DISSOLVED : Nat := 4

def twoThirds : Quota := ⟨2, 3, false, .totalMembership⟩
def majority : Quota := ⟨1, 2, true, .totalMembership⟩
def oneFifth : Quota := ⟨1, 5, false, .totalMembership⟩
def oneQuarter : Quota := ⟨1, 4, false, .totalMembership⟩
def oneThird : Quota := ⟨1, 3, false, .bodyMembers⟩

def pakistan2025Clauses : List Clause := [
  ⟨"2A", ⟨"body", "2A", ""⟩,
    .entrench .islamicInjunctions2A_227 "The Objectives Resolution forms substantive constitutional text, not an express amendment veto.",
    "The principles and provisions set out in the Objectives Resolution reproduced in the Annex are hereby made substantive part of the Constitution"⟩,
  ⟨"6.1", ⟨"body", "6", "1"⟩,
    .entrench .highTreason6_2A "Abrogation, subversion, suspension or holding in abeyance by unconstitutional means, including attempts and conspiracies, constitutes high treason.",
    "the Constitution by use of force or show of force or by any other unconstitutional means shall be guilty of high treason."⟩,
  ⟨"6.2A", ⟨"body", "6", "2A"⟩,
    .entrench .highTreason6_2A "Courts may not validate acts of high treason under clauses (1) and (2).",
    "shall not be validated by any court including the [Federal Constitutional Court,] Supreme Court and a High Court."⟩,
  ⟨"8.1", ⟨"body", "8", "1"⟩,
    .entrench .fundamentalRights8 "Inconsistent laws, customs and usages are void to the extent of inconsistency, subject to Article 8's exceptions.",
    "inconsistent with the rights conferred by this Chapter, shall, to the extent of such inconsistency, be void."⟩,
  ⟨"8.2", ⟨"body", "8", "2"⟩,
    .entrench .fundamentalRights8 "A law taking away or abridging these rights is void to the extent of contravention. This is not an express unamendability clause.",
    "The State shall not make any law which takes away or abridges the rights so conferred"⟩,
  ⟨"47.2", ⟨"body", "47", "2"⟩,
    .procedure "Not less than half the total membership of either House may give the prescribed written notice of removal or impeachment.",
    "Not less than one-half of the total membership of either House may give to the Speaker of the National Assembly"⟩,
  ⟨"47.8", ⟨"body", "47", "8"⟩,
    .powerRule .impeachHighOffice .parliamentJoint "Removal for incapacity or impeachment for constitutional violation or gross misconduct requires two-thirds of total membership in joint sitting.",
    "a resolution is passed at the joint sitting by the votes of not less than two-thirds of the total membership"⟩,
  ⟨"48.1", ⟨"body", "48", "1"⟩,
    .procedure "The President ordinarily acts on Cabinet or PM advice; reconsideration may be requested within fifteen days, and reconsidered advice acted upon within ten.",
    "the President shall act [on and] in accordance with the advice of the Cabinet [or the Prime Minister]"⟩,
  ⟨"48.2", ⟨"body", "48", "2"⟩,
    .procedure "Discretion and the corresponding ouster apply where the Constitution empowers the President to act in his discretion.",
    "the President shall act in his discretion in respect of any matter in respect of which he is empowered by the Constitution to do so"⟩,
  ⟨"48.5.a", ⟨"body", "48", "5/a"⟩,
    .procedure "Where the President dissolves the National Assembly, the President appoints a general election date not later than ninety days from dissolution (compare the general Art. 224(2) deadline).",
    "appoint a date, not later than ninety days from the date of the dissolution, for the holding of a general election to the Assembly"⟩,
  ⟨"51.1", ⟨"body", "51", "1"⟩,
    .seatCount .nationalAssembly NA_TOTAL,
    "There shall be [three hundred and thirty-six] seats for members in the National Assembly, including seats reserved for women and non-Muslims."⟩,
  ⟨"52", ⟨"body", "52", ""⟩,
    .procedure "Unless sooner dissolved, the National Assembly lasts five years from its first meeting.",
    "The National Assembly shall, unless sooner dissolved, continue for a term of five years from the day of its first meeting"⟩,
  ⟨"54.2", ⟨"body", "54", "2"⟩,
    .procedure "At least three NA sessions per year, no more than 120 days between sessions, and at least 130 working days annually.",
    "There shall be at least [three] sessions of the National Assembly every year, and not more than one hundred and twenty days shall intervene"⟩,
  ⟨"54.3", ⟨"body", "54", "3"⟩,
    .powerRule .requisitionSession .speaker "At least a quarter of NA total membership can require a meeting within fourteen days; only the Speaker may then prorogue it.",
    "On a requisition signed by not less than one-fourth of the total membership of the National Assembly, the Speaker shall summon the National Assembly"⟩,
  ⟨"55.1", ⟨"body", "55", "1"⟩,
    .procedure "The default NA denominator is members present and voting. The presiding member has only a casting vote.",
    "all decisions of the National Assembly shall be taken by majority of the members present and voting"⟩,
  ⟨"58.1", ⟨"body", "58", "1"⟩,
    .powerRule .adviseDissolution .primeMinister "Unless sooner dissolved, the NA dissolves forty-eight hours after valid PM advice.",
    "the National Assembly shall, unless sooner dissolved, stand dissolved at the expiration of forty-eight hours after the Prime Minister has so advised."⟩,
  ⟨"58.1.expl", ⟨"body", "58", "1/expl"⟩,
    .powerRule .adviseDissolution .primeMinister "Excludes a PM subject to pending notice or a passed no-confidence resolution, or continuing after resignation or dissolution.",
    "a notice of a resolution for a vote of noconfidence has been given in the National Assembly but has not been voted upon"⟩,
  ⟨"58.2", ⟨"body", "58", "2"⟩,
    .procedure "Following a successful no-confidence vote the President may dissolve only if a session establishes that no alternative member commands a majority.",
    "no other member of the National Assembly commands the confidence of the majority of the members of the National Assembly"⟩,
  ⟨"59.1", ⟨"body", "59", "1"⟩,
    .seatCount .senate SENATE_TOTAL,
    "The Senate shall consist of [ninety-six] members, of whom,- (a) fourteen shall be elected by the members of each Provincial Assembly"⟩,
  ⟨"59.3", ⟨"body", "59", "3"⟩,
    .procedure "The Senate is not dissolved. Members serve staggered six-year terms.",
    "The Senate shall not be subject to dissolution but the term of its members, who shall retire as follows, shall be six years"⟩,
  ⟨"63A.1", ⟨"body", "63A", "1"⟩,
    .antiDefection .partyHead true true,
    "a vote of confidence or a vote of no-confidence; or (iii) a Money Bill or a Constitution (Amendment) Bill; he may be declared in writing by the Party Head"⟩,
  ⟨"63A.1.b", ⟨"body", "63A", "1/b"⟩,
    .procedure "The parliamentary party issues the direction. Departure permits a party-head declaration after an opportunity to show cause, not automatic annulment of the vote.",
    "votes or abstains from voting in the House contrary to any direction issued by the Parliamentary Party to which he belongs"⟩,
  ⟨"75.1", ⟨"body", "75", "1"⟩,
    .powerRule .legislate .president "A presented Bill has a ten-day assent period; a Bill other than a Money Bill may be returned. Article 239 separately prescribes the amendment route.",
    "When a Bill is presented to the President for assent, the President shall, within [ten] days"⟩,
  ⟨"75.2", ⟨"body", "75", "2"⟩,
    .powerRule .legislate .parliamentJoint "A returned Bill repassed in joint sitting by a majority present and voting must receive assent in ten days, else assent is deemed. This is not a substitute for Article 239.",
    "the President shall give his assent within ten days, failing which such assent shall be deemed to have been given."⟩,
  ⟨"89.1", ⟨"body", "89", "1"⟩,
    .powerRule .promulgateOrdinance .president "Neither House may be in session; the President must be satisfied immediate action is necessary.",
    "except when the [Senate or] National Assembly is in session, if satisfied that circumstances exist which render it necessary to take immediate action"⟩,
  ⟨"89.2.a.i", ⟨"body", "89", "2/a/i"⟩,
    .timeLimit .promulgateOrdinance 120 (some 1),
    "the National Assembly may by a resolution extend the Ordinance for a further period of one hundred and twenty days"⟩,
  ⟨"89.2.a.ii", ⟨"body", "89", "2/a/ii"⟩,
    .timeLimit .promulgateOrdinance 120 (some 1),
    "either House may by a resolution extend it for a further period of one hundred and twenty days"⟩,
  ⟨"89.laying", ⟨"body", "89", "2/a"⟩,
    .procedure "Lay an Article 73(2) ordinance before the NA, others before both Houses. Earlier disapproval by the NA or either House respectively ends it. Each may be extended only once.",
    "before both Houses if it [does not contain provisions dealing with any of the matters referred to in sub-paragraph (i)]"⟩,
  ⟨"95.1", ⟨"body", "95", "1"⟩,
    .powerRule .noConfidence .nationalAssembly "Moving requires at least one-fifth of total membership.",
    "moved by not less than twenty per centum of the total membership of the National Assembly"⟩,
  ⟨"95.2", ⟨"body", "95", "2"⟩,
    .powerRule .noConfidence .nationalAssembly "The vote must be held no earlier than three and no later than seven days after moving.",
    "shall not be voted upon before the expiration of three days, or later than seven days, from the day on which such resolution is moved"⟩,
  ⟨"95.3", ⟨"body", "95", "3"⟩,
    .powerRule .noConfidence .nationalAssembly "A motion cannot be moved while the NA considers demands for grants in the annual budget.",
    "shall not be moved in the National Assembly while the National Assembly is considering demands for grants submitted to it in the Annual Budget Statement."⟩,
  ⟨"95.4", ⟨"body", "95", "4"⟩,
    .powerRule .noConfidence .nationalAssembly "Passing requires a majority of the total membership and terminates the PM's tenure.",
    "passed by a majority of the total membership of the National Assembly, the Prime Minister shall cease to hold office."⟩,
  ⟨"175A.2", ⟨"body", "175A", "2"⟩,
    .jcpComposition JCP_TOTAL 7 5 5 5 3,
    "two members from the Senate and two members from the National Assembly of whom two shall be from the Treasury Benches"⟩,
  ⟨"175A.2.vii.prov", ⟨"body", "175A", "2/vii/prov"⟩,
    .procedure "Dissolution substitutes senators for the NA members of the Commission; it does not shrink the thirteen-member roster.",
    "when the National Assembly stands dissolved, the remaining two members, for the purpose of this paragraph, shall be nominated from the Senate"⟩,
  ⟨"175A.3", ⟨"body", "175A", "3"⟩,
    .powerRule .appointChiefJustice .specialCommittee "Choose among the three most senior judges of the relevant court. The PM forwards the nominee to the President.",
    "The Committee shall send the name of the nominee to the Prime Minister who shall forward the same to the President for appointment"⟩,
  ⟨"175A.firstChief", ⟨"body", "175A", "3/prov"⟩,
    .powerRule .appointChiefJustice .president "For the first FCC Chief Justice only: appoint a Supreme Court judge on PM advice.",
    "the President shall, on advice of the Prime Minister, appoint the first Chief Justice of the Federal Constitutional Court from amongst the Judges of the Supreme Court"⟩,
  ⟨"175A.firstBatch", ⟨"body", "175A", "3/prov"⟩,
    .powerRule .appointFCC .president "For the first FCC batch only: appointment on PM advice in consultation with the FCC Chief Justice.",
    "shall be made by the President, on advice of the Prime Minister in consultation with the Chief Justice of the Federal Constitutional Court"⟩,
  ⟨"175A.sunset", ⟨"body", "175A", "3/prov"⟩,
    .procedure "The transitional first-appointment provisos and their sunset proviso omit themselves upon those appointments.",
    "the second, third and this proviso shall stand omitted on the appointment of the first Chief Justice and the Judges under the above said provisos."⟩,
  ⟨"175A.3A", ⟨"body", "175A", "3A"⟩,
    .specialCommitteeRule SPECIAL_COMM_TOTAL 8 SPECIAL_COMM_DISSOLVED 3,
    "eight members from the National Assembly; and (ii) four members from the Senate: Provided that when the National Assembly stands dissolved"⟩,
  ⟨"175A.3C", ⟨"body", "175A", "3C"⟩,
    .powerRule .appointChiefJustice .specialCommittee "Nominate with at least two-thirds of total committee membership within fourteen days before retirement.",
    "The Committee, by the majority of not less than two-thirds of its total membership, within fourteen days prior to the retirement"⟩,
  ⟨"175A.8", ⟨"body", "175A", "8"⟩,
    .powerRule .appointFCC .jcp "Nominate one person per vacancy by majority of total membership; the PM forwards the name to the President.",
    "The Commission, by the majority of its total membership, shall nominate one person for each vacancy of a Judge"⟩,
  ⟨"175A.18", ⟨"body", "175A", "18"⟩,
    .powerRule .evaluateHighCourtJudges .jcp "The Commission in clause (2) conducts annual performance evaluations; this does not grant it a summary removal power.",
    "The Commission in clause (2) shall conduct an annual performance evaluation of Judges of the High Courts."⟩,
  ⟨"175A.22", ⟨"body", "175A", "22"⟩,
    .powerRule .requisitionSession .jcp "One-third may request a meeting in writing. The chair has fifteen days; if the chair fails, the secretary has seven more.",
    "One-third of the members of the Commission may requisition a meeting of the Commission by sending a written request to the Chairperson"⟩,
  ⟨"175A.23", ⟨"body", "175A", "23"⟩,
    .powerRule .appointFCC .jcp "Any commission member may propose a nomination for an anticipated or actual vacancy; this is not selection by a single member.",
    "any member of the Commission may give nominations in the Commission for appointment against such vacancy."⟩,
  ⟨"175C.1", ⟨"body", "175C", "1"⟩,
    .powerRule .appointFCC .president "The President appoints the FCC Chief Justice and other FCC judges in accordance with Article 175A.",
    "each of the other Judges thereof shall be appointed by the President in accordance with Article 175A."⟩,
  ⟨"175E.1", ⟨"body", "175E", "1"⟩,
    .powerRule .judicialReview .fcc "Exclusive original jurisdiction over disputes between two or more governments, with declaratory judgments only under clause (2).",
    "to the exclusion of every other court, have original jurisdiction in any dispute between any two or more Governments."⟩,
  ⟨"175E.3", ⟨"body", "175E", "3"⟩,
    .powerRule .judicialReview .fcc "On an application, public importance involving enforcement of fundamental rights permits an Article 199-type order, without prejudice to Article 199.",
    "the jurisdiction under this clause shall only be exercised if an application is filed by a person in that Court."⟩,
  ⟨"175F.1", ⟨"body", "175F", "1"⟩,
    .powerRule .judicialReview .fcc "High Court appeals as provided by statute, certified substantial constitutional question, or Article 199 with leave, subject to the proviso.",
    "if the High Court certifies that the case involves a substantial question of law as to the interpretation of the Constitution"⟩,
  ⟨"189.1", ⟨"body", "189", "1"⟩,
    .procedure "FCC determinations of law or principles of law bind all other courts including the Supreme Court.",
    "or is based upon or enunciates a principle of law, be binding on all other courts in Pakistan including the Supreme Court."⟩,
  ⟨"189.2", ⟨"body", "189", "2"⟩,
    .procedure "Supreme Court determinations of law or principles of law bind all other courts except the FCC.",
    "or is based upon or enunciates a principle of law, be binding on all other courts in Pakistan except the Federal Constitutional Court."⟩,
  ⟨"199.1", ⟨"body", "199", "1"⟩,
    .powerRule .judicialReview .highCourt "Constitutional writ jurisdiction on application where no other adequate remedy exists, subject to the Constitution.",
    "Subject to the Constitution, a High Court may, if it is satisfied that no other adequate remedy is provided by law"⟩,
  ⟨"203B.c", ⟨"body", "203B", "c"⟩,
    .procedure "The definition of law for the Federal Shariat Court chapter excludes the Constitution; Islamic amendment supremacy is an interpretive assumption.",
    "includes any custom or usage having the force of law but does not include the Constitution"⟩,
  ⟨"224.1", ⟨"body", "224", "1"⟩,
    .procedure "For natural expiry the election window is sixty days following scheduled expiry. The edition separately says results not later than fourteen days before that day.",
    "within a period of sixty days immediately following the day on which the term of the Assembly is due to expire"⟩,
  ⟨"224.1A", ⟨"body", "224", "1A"⟩,
    .procedure "The President appoints a federal caretaker Cabinet. The outgoing PM and Opposition Leader are consulted about the caretaker PM; disagreement follows Article 224A.",
    "the President, or the Governor, as the case may be, shall appoint a care-taker Cabinet"⟩,
  ⟨"224.2", ⟨"body", "224", "2"⟩,
    .procedure "After dissolution election within ninety days; results within fourteen days after polls.",
    "a general election to the Assembly shall be held within a period of ninety days after the dissolution"⟩,
  ⟨"227.1", ⟨"body", "227", "1"⟩,
    .entrench .islamicInjunctions2A_227 "Conform existing laws to Quran and Sunnah; enact no repugnant law. Clauses (2) and (3) specify implementation and protect non-Muslim personal laws and status.",
    "All existing laws shall be brought in conformity with the Injunctions of Islam as laid down in the Holy Quran and Sunnah"⟩,
  ⟨"232.1", ⟨"body", "232", "1"⟩,
    .powerRule .proclaimEmergency .president "Grave threat from war, external aggression or internal disturbance beyond provincial control. The internal-disturbance and own-action provisos also apply.",
    "threatened by war or external aggression, or by internal disturbance beyond the power of a Provincial Government to control"⟩,
  ⟨"232.provincial", ⟨"body", "232", "1/prov"⟩,
    .powerRule .proclaimEmergency .provincialAssembly "The internal-disturbance proviso requires a resolution from the affected Provincial Assembly.",
    "a resolution from the Provincial Assembly of that Province shall be required: Provided further that if the President acts on his own"⟩,
  ⟨"232.ownAction", ⟨"body", "232", "1/prov"⟩,
    .powerRule .proclaimEmergency .president "If acting on his own, the President must obtain approval by each House within ten days. Waiver of the provincial requirement is not express.",
    "the Proclamation of Emergency shall be placed before both Houses of Majlis-e-Shoora (Parliament) for approval by each House within ten days."⟩,
  ⟨"232.2.c", ⟨"body", "232", "2/c"⟩,
    .procedure "Post-proclamation Federal Government Order assuming provincial functions excludes powers of the Provincial Assembly and is subject to the High Court proviso.",
    "any body or authority in the Province other than the Provincial Assembly, and make such incidental and consequential provisions"⟩,
  ⟨"232.HC", ⟨"body", "232", "2/prov"⟩,
    .entrench .highCourtEmergencyShield232_2c "No assumption of High Court powers or suspension of constitutional provisions relating to High Courts under paragraph (c).",
    "or to suspend either in whole or in part the operation of any provisions of the Constitution relating to High Courts."⟩,
  ⟨"232.6", ⟨"body", "232", "6"⟩,
    .procedure "Parliament may extend the NA term by law by at most one year, never beyond six months after emergency cessation. This clause does not prescribe a joint sitting.",
    "for a period not exceeding one year and not extending in any case beyond a period of six months after the Proclamation has ceased to be in force."⟩,
  ⟨"232.7", ⟨"body", "232", "7"⟩,
    .powerRule .proclaimEmergency .parliamentJoint "Joint sitting within thirty days. Lapse after two months unless approved. Disapproval requires a majority of total bicameral membership, not a majority of those present.",
    "a joint sitting which shall be summoned by the President to meet within thirty days of the Proclamation being issued"⟩,
  ⟨"232.7.b", ⟨"body", "232", "7/b"⟩,
    .powerRule .proclaimEmergency .parliamentJoint "Disapprove by majority of total joint membership.",
    "a resolution disapproving the proclamation being passed by the votes of the majority of the total membership of the two Houses in joint sitting."⟩,
  ⟨"232.8", ⟨"body", "232", "8"⟩,
    .powerRule .proclaimEmergency .senate "If the NA was dissolved at issue, the four-month expiry rule applies if no election was held and the Senate did not earlier approve.",
    "it shall cease to be in force at the expiration of that period unless it has earlier been approved by a resolution of the Senate."⟩,
  ⟨"233.1", ⟨"body", "233", "1"⟩,
    .procedure "Emergency law or action otherwise within competence is not restricted by Articles 15–19 and 24. Such law lapses to the extent of incompetency when the emergency ends.",
    "Nothing contained in Articles 15, 16, 17, 18, 19, and 24 shall, while a Proclamation of Emergency is in force, restrict the power of the State"⟩,
  ⟨"233.2", ⟨"body", "233", "2"⟩,
    .powerRule .suspendRights .president "During emergency an Order may suspend access to courts and proceedings for specified Part II, Chapter 1 rights in all or part of Pakistan; it does not erase every right.",
    "any proceeding in any court which is for the enforcement, or involves the determination of any question as to the infringement, of any of the Rights so specified"⟩,
  ⟨"233.3", ⟨"body", "233", "3"⟩,
    .procedure "Lay the Order before both Houses separately for approval as soon as may be; Article 232(7) and (8) also apply.",
    "as soon as may be, be laid before [both Houses of Majlis-e-Shoora (Parliament) separately] for approval"⟩,
  ⟨"234.3", ⟨"body", "234", "3"⟩,
    .procedure "Failure of provincial constitutional machinery has a separate two-month approval/renewal cycle, maximum six months (with a dissolved-NA Senate branch in clause (4)). Do not import that limit into Article 232.",
    "for a further period not exceeding two months at a time; but no such Proclamation shall in any case remain in force for more than six months."⟩,
  ⟨"236.2", ⟨"body", "236", "2"⟩,
    .procedure "A validity ouster for Proclamations or Orders made under Part X; it is not a general abolition of courts.",
    "The validity of any Proclamation issued or Order made under this part shall not be called in question in any court."⟩,
  ⟨"238", ⟨"body", "238", ""⟩,
    .procedure "Amendment is by Act of Parliament subject to Part XI.",
    "Subject to this Part, the Constitution may be amended by Act of [Majlis-e-Shoora (Parliament)]."⟩,
  ⟨"239.1", ⟨"body", "239", "1"⟩,
    .amendRoute twoThirds twoThirds .president .provincialLimits239_4 twoThirds,
    "A Bill to amend the Constitution may originate in either House and, when the Bill has been passed by the votes of not less than two-thirds of the total membership"⟩,
  ⟨"239.2", ⟨"body", "239", "2"⟩,
    .procedure "The unchanged text requires two-thirds of total membership in the receiving House, then presentation to the President, subject to the provincial-limits rule.",
    "it shall, subject to the provisions of clause (4), be presented to the President for assent."⟩,
  ⟨"239.3", ⟨"body", "239", "3"⟩,
    .procedure "Changes by the receiving House require the originating House to pass the amended text by the same two-thirds threshold.",
    "the Bill as amended by the former House is passed by the latter by the votes of not less than two-thirds of its total membership"⟩,
  ⟨"239.4", ⟨"body", "239", "4"⟩,
    .entrench .provincialLimits239_4 "If a Bill would alter the limits of a Province, its Assembly must pass it by at least two-thirds of total membership before presidential presentation.",
    "unless it has been passed by the Provincial Assembly of that Province by the votes of not less than two-thirds of its total membership."⟩,
  ⟨"239.5", ⟨"body", "239", "5"⟩,
    .amendOuster true false,
    "Notwithstanding anything contained in the Constitution and any judgment of any court, no court shall have jurisdiction to call in question any amendment to the Constitution on any ground whatsoever."⟩,
  ⟨"239.6", ⟨"body", "239", "6"⟩,
    .amendOuster false true,
    "there is no limitation whatever on the power of the Majlis-e-Shoora (Parliament) to amend any of the provisions of the Constitution."⟩,
  ⟨"243.4", ⟨"body", "243", "4"⟩,
    .powerRule .controlArmedForces .president "On PM advice the President appoints the Army chief concurrently chief of Defence Forces, Naval chief and Air chief.",
    "The President shall, on advice of the Prime Minister, appoint- (a) the Chief of the Army Staff concurrently the Chief of the Defense Forces"⟩,
  ⟨"243.7", ⟨"body", "243", "7"⟩,
    .procedure "Life rank, privileges and uniform are restricted to Field Marshal, Marshal of the Air Force and Admiral of the Fleet.",
    "Field Marshal, Marshal of the Air Force or Admiral of the Fleet, such officer shall retain the rank, privileges and remain in uniform for life."⟩,
  ⟨"243.8", ⟨"body", "243", "8"⟩,
    .powerRule .impeachHighOffice .parliamentJoint "Only the three named ranks receive the Article 47 grounds and procedure for removal.",
    "shall not be removed from office except on the ground or charges and in the manner provided under Article 47."⟩,
  ⟨"243.9", ⟨"body", "243", "9"⟩,
    .procedure "Article 248 applies mutatis mutandis to the three named ranks, not all members of the Armed Forces.",
    "as applicable to the President, shall mutatis mutandis apply to Field Marshal, Marshal of the Air Force and Admiral of the Fleet."⟩,
  ⟨"245.1", ⟨"body", "245", "1"⟩,
    .powerRule .callArmedForcesInAid .cabinet "Under federal directions, subject to law, the Armed Forces act in aid of civil power when called upon.",
    "subject to law, act in aid of civil power when called upon to do so."⟩,
  ⟨"245.2", ⟨"body", "245", "2"⟩,
    .procedure "Courts cannot question the validity of a federal direction under clause (1).",
    "The validity of any direction issued by the Federal Government under clause (1) shall not be called in question in any court."⟩,
  ⟨"245.3", ⟨"body", "245", "3"⟩,
    .procedure "Article 199 jurisdiction is excluded for the area while aid continues. Proceedings already pending immediately before deployment are saved; see also clause (4) for new proceedings.",
    "A High Court shall not exercise any jurisdiction under Article 199 in relation to any area in which the Armed Forces of Pakistan are, for the time being, acting in aid of civil power"⟩,
  ⟨"248.2", ⟨"body", "248", "2"⟩,
    .immunity .president true false,
    "No criminal proceedings whatsoever shall be initiated or continued against the President for his life and for a Governor during his term of office in any court."⟩,
  ⟨"248.exception", ⟨"body", "248", "3/prov"⟩,
    .procedure "The criminal-proceedings and arrest protections in clauses (2) and (3) do not apply while an ex-President holds a public office.",
    "shall not apply during the period the President holds a public office after he ceases to be the President."⟩
]

set_option maxRecDepth 8192 in
theorem pakistan2025_ids_nodup : (pakistan2025Clauses.map (·.id)).Nodup :=
  PkLaw.Trees.KeyCheck.nodup_of_build _ (by decide +kernel)

set_option maxRecDepth 8192 in
theorem pakistan2025_all_anchors_live :
    pakistan2025Clauses.all (fun c => c.anchor.resolvesIn PkLaw.constitution1973) = true := by
  decide +kernel

theorem pakistan2025_quotes_nonempty :
    pakistan2025Clauses.all (fun c => !c.quote.isEmpty) = true := by decide +kernel

theorem na_two_thirds_exact : twoThirds.minVotes NA_TOTAL = 224 := by decide +kernel
theorem senate_two_thirds_exact : twoThirds.minVotes SENATE_TOTAL = 64 := by decide +kernel
theorem na_majority_exact : majority.minVotes NA_TOTAL = 169 := by decide +kernel
theorem na_no_conf_move_exact : oneFifth.minVotes NA_TOTAL = 68 := by decide +kernel
theorem na_requisition_exact : oneQuarter.minVotes NA_TOTAL = 84 := by decide +kernel
theorem senate_majority_exact : majority.minVotes SENATE_TOTAL = 49 := by decide +kernel
theorem joint_majority_exact : majority.minVotes JOINT_TOTAL = 217 := by decide +kernel
theorem jcp_majority_exact : majority.minVotes JCP_TOTAL = 7 := by decide +kernel
theorem jcp_requisition_exact : oneThird.minVotes JCP_TOTAL = 5 := by decide +kernel
theorem special_comm_two_thirds_exact : twoThirds.minVotes SPECIAL_COMM_TOTAL = 8 := by decide +kernel
theorem special_comm_dissolved_two_thirds_exact :
    twoThirds.minVotes SPECIAL_COMM_DISSOLVED = 3 := by decide +kernel

/-- For each reported threshold the count is attainable and passes the actual
vote predicate; *every* smaller natural number fails it, not just its predecessor. -/
theorem pakistan2025_thresholds_least :
    ([(twoThirds, NA_TOTAL), (twoThirds, SENATE_TOTAL), (majority, NA_TOTAL),
      (oneFifth, NA_TOTAL), (oneQuarter, NA_TOTAL), (majority, SENATE_TOTAL),
      (majority, JOINT_TOTAL), (majority, JCP_TOTAL), (oneThird, JCP_TOTAL),
      (twoThirds, SPECIAL_COMM_TOTAL), (twoThirds, SPECIAL_COMM_DISSOLVED)] : List (Quota × Nat)).all
      (fun (q, total) =>
        let n := q.minVotes total
        decide (n ≤ total) && q.metBy n total && (List.range n).all (fun v => !q.metBy v total))
      = true := by decide +kernel

end Godel
