/** A syntax error at [start, end): what the compiler stops at. */
export class ParseError extends Error {
  constructor(public start: number, public end: number, message: string) {
    super(message);
  }
}
